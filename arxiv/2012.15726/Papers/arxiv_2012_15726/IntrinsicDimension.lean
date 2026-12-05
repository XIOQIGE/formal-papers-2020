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

public import Papers.arxiv_2012_15726.MatrixLemmas
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Intrinsic Dimension and Refined Matrix Concentration (`arxiv:2012.15726`)

Formalizes Section 3.1 (`subsec:intdim`) and Appendix B (`sec:intdim`) from
Rizk–Colin–Thomas–Draief (`arXiv:2012.15726`), built on `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Intrinsic dimension (`intdim`)**: `intdim S = S.trace / ‖S‖` (`Matrix.intrinsicDim`), with
   `1 ≤ intdim S ≤ Fintype.card d` for nonzero positive semidefinite `S`, nonnegativity, and
   positive scale invariance.
2. **Functional-calculus Markov inequality (`lma:intdim-markov`)**: `intdim_markov_lambdaMax` for
   random Hermitian matrices, `intdim_markov_norm_of_posSemidef` for a.e. positive semidefinite
   matrices (`‖Z‖ = Z.lambdaMax`), and the 1×1 counterexample `not_intdim_markov_norm_hermitian`
   showing that replacing `lambdaMax` by `‖·‖` fails for general non-PSD Hermitian matrices.
3. **Intrinsic convex trace bound (`lma:intdim-cvx`)**: `intdim_cvx` and `intdim_cvx_of_zero`
   bounding `(cfc φ Z).trace` by `intdim Z * φ ‖Z‖ + (card d - intdim Z) * φ 0` for convex `φ`
   on `[0, ‖Z‖]` and positive semidefinite `Z`.
4. **Intrinsic-dimension Matrix Hoeffding / Chernoff upper tail (`thm:hoef-intdim`)**:
   `hoef_intdim` with prefactor `2 * intdim E_S` and rate
   `(exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L)`.
5. **Upper and lower intrinsic dimensions (`updim`, `lowdim`)**: `updim S` and `lowdim S`
   rescaling the trace between `S.lambdaMin` and `‖S‖`, with `updim S + lowdim S = card d`,
   `1 ≤ updim S, lowdim S ≤ card d - 1`, and positive scale invariance.
6. **Refined convex trace bound (`lma:updim-cvx`)**: `updim_cvx` bounding `(cfc φ Z).trace` by
   `updim Z * φ ‖Z‖ + lowdim Z * φ Z.lambdaMin`, and `updim_cvx_le_intdim_cvx` proving it is
   always tighter than `intdim_cvx`.
7. **Refined intrinsic Matrix Chernoff (`thm:chernoff-matrix-int`)**:
   `chernoff_matrix_int_lambdaMin` and `chernoff_matrix_int_norm` with condition-number-dependent
   effective dimensions `d_tilde_min` and `d_tilde_max`.
8. **Refined intrinsic Matrix Bernstein (`intdim.tex:233-264`)**: `bernstein_matrix_int_lambdaMax`,
   `bernstein_matrix_int_norm`, the `1 / 4 ≤ ‖V‖` specialization
   `bernstein_matrix_int_norm_quarter`, and counterexamples `not_bernstein_matrix_int_unscaled`
   illustrating the two errata in the unscaled statement.

## Source correspondence

* `intdim.tex` and `convergence.tex:85-106`:
  - Definition (`intdim.tex:27-33`, `convergence.tex:85-90`): `intdim`, `intdim_def`,
    `one_le_intdim`, `intdim_le_card`.
  - `lma:intdim-markov`: `intdim_markov_lambdaMax`, `intdim_markov_norm_of_posSemidef`,
    `not_intdim_markov_norm_hermitian`.
  - `lma:intdim-cvx`: `intdim_cvx`, `intdim_cvx_of_zero`.
  - `thm:hoef-intdim`: `hoef_intdim`.
  - Definition (`intdim.tex:122-133`, `convergence.tex:95-106`): `updim`, `lowdim`,
    `updim_add_lowdim_eq_card`, `one_le_updim`, `one_le_lowdim`, `updim_le_card_sub_one`,
    `lowdim_le_card_sub_one`, `updim_smul_of_pos`, `lowdim_smul_of_pos`.
  - `lma:updim-cvx`: `updim_cvx`, `updim_cvx_le_intdim_cvx`.
  - `thm:chernoff-matrix-int`: `chernoff_matrix_int_lambdaMin`, `chernoff_matrix_int_norm`.
  - Refined Matrix Bernstein (`intdim.tex:233-264`): `bernstein_matrix_int_lambdaMax`,
    `bernstein_matrix_int_norm`, `bernstein_matrix_int_norm_quarter`,
    `not_bernstein_matrix_int_unscaled`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2012_15726

/-! ### 1. Intrinsic Dimension (`intdim`) -/

section IntrinsicDimDefs

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Intrinsic dimension** of a matrix `S : Matrix d d ℝ`, defined as `S.trace / ‖S‖`
(`Matrix.intrinsicDim`, returning `0` when `S = 0`). -/
def intdim (S : Matrix d d ℝ) : ℝ := S.intrinsicDim

theorem intdim_def (S : Matrix d d ℝ) : intdim S = S.trace / ‖S‖ := by
  unfold intdim; exact S.intrinsicDim_def
theorem intdim_eq_intrinsicDim (S : Matrix d d ℝ) : intdim S = S.intrinsicDim := by
  unfold intdim; rfl
theorem intdim_nonneg {S : Matrix d d ℝ} (hS : S.PosSemidef) : 0 ≤ intdim S :=
  hS.intrinsicDim_nonneg
theorem one_le_intdim {S : Matrix d d ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) : 1 ≤ intdim S :=
  hS.one_le_intrinsicDim_of_ne_zero hS0
theorem intdim_le_card {S : Matrix d d ℝ} (hS : S.PosSemidef) : intdim S ≤ (Fintype.card d : ℝ) :=
  hS.intrinsicDim_le_card
theorem intdim_smul_of_pos (S : Matrix d d ℝ) {c : ℝ} (hc : 0 < c) : intdim (c • S) = intdim S :=
  Matrix.intrinsicDim_smul_of_pos S hc
end IntrinsicDimDefs

/-! ### 2. Functional-Calculus Markov Inequality (`lma:intdim-markov`) -/

section IntdimMarkov

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma trace_cfc_nonneg_of_hermitian {A : Matrix d d ℝ} (hA : A.IsHermitian)
    {ψ : ℝ → ℝ} (hψ_nonneg : ∀ x, 0 ≤ ψ x) : 0 ≤ (cfc ψ A).trace := by
  rw [hA.trace_cfc ψ]
  exact Finset.sum_nonneg fun i _ ↦ hψ_nonneg _

private lemma psi_le_trace_cfc_of_lambdaMax_ge [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    {t : ℝ} (ht : t ≤ A.lambdaMax) : ψ t ≤ (cfc ψ A).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [hA.trace_cfc ψ]
  exact (hψ_mono (hi₀ ▸ ht)).trans
    (Finset.single_le_sum (fun i _ ↦ hψ_nonneg _) (Finset.mem_univ i₀))

/-- **Functional-calculus Markov inequality (`lma:intdim-markov`, Hermitian form)**: for a random
Hermitian matrix `Z` and non-decreasing `ψ : ℝ → ℝ` with `ψ ≥ 0` and `ψ t > 0`,
`μ.real {ω | t ≤ (Z ω).lambdaMax} ≤ (ψ t)⁻¹ * ∫ ω, (cfc ψ (Z ω)).trace ∂μ`. -/
theorem intdim_markov_lambdaMax [Nonempty d] {Z : Ω → Matrix d d ℝ}
    (hZ_herm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hint : Integrable (fun ω ↦ (cfc ψ (Z ω)).trace) μ)
    {t : ℝ} (hψt : 0 < ψ t) :
    μ.real {ω | t ≤ (Z ω).lambdaMax} ≤ (ψ t)⁻¹ * ∫ ω, (cfc ψ (Z ω)).trace ∂μ := by
  have hsub : {ω | t ≤ (Z ω).lambdaMax} ⊆
      {ω | ψ t ≤ (cfc ψ (Z ω)).trace} ∪ {ω | ¬ (Z ω).IsHermitian} := fun ω hω ↦ by
    by_cases hH : (Z ω).IsHermitian
    · exact Or.inl (psi_le_trace_cfc_of_lambdaMax_ge hH hψ_mono hψ_nonneg hω)
    · exact Or.inr hH
  have hnull : μ.real {ω | ¬ (Z ω).IsHermitian} = 0 := by
    rw [Measure.real, ae_iff.mp hZ_herm, ENNReal.toReal_zero]
  have hmeas_le : μ.real {ω | t ≤ (Z ω).lambdaMax} ≤ μ.real {ω | ψ t ≤ (cfc ψ (Z ω)).trace} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ (cfc ψ (Z ω)).trace := by
    filter_upwards [hZ_herm] with ω hH
    exact trace_cfc_nonneg_of_hermitian hH hψ_nonneg
  have hmarkov : ψ t * μ.real {ω | t ≤ (Z ω).lambdaMax} ≤ ∫ ω, (cfc ψ (Z ω)).trace ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le hψt.le).trans
      (mul_meas_ge_le_integral_of_nonneg hnn hint (ψ t))
  exact (le_inv_mul_iff₀ hψt).mpr hmarkov

/-- **Functional-calculus Markov inequality (`lma:intdim-markov`, PSD operator norm)**: when `Z ω`
is a.e. positive semidefinite (`‖Z ω‖ = (Z ω).lambdaMax`),
`μ.real {ω | t ≤ ‖Z ω‖} ≤ (ψ t)⁻¹ * ∫ ω, (cfc ψ (Z ω)).trace ∂μ`. -/
theorem intdim_markov_norm_of_posSemidef [Nonempty d] {Z : Ω → Matrix d d ℝ}
    (hZ_psd : ∀ᵐ ω ∂μ, (Z ω).PosSemidef)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hint : Integrable (fun ω ↦ (cfc ψ (Z ω)).trace) μ)
    {t : ℝ} (hψt : 0 < ψ t) :
    μ.real {ω | t ≤ ‖Z ω‖} ≤ (ψ t)⁻¹ * ∫ ω, (cfc ψ (Z ω)).trace ∂μ := by
  have hZ_herm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian := hZ_psd.mono fun _ hω ↦ hω.isHermitian
  have hnull : μ.real {ω | ¬ (Z ω).PosSemidef} = 0 := by
    rw [Measure.real, ae_iff.mp hZ_psd, ENNReal.toReal_zero]
  have hsub : {ω | t ≤ ‖Z ω‖} ⊆
      {ω | t ≤ (Z ω).lambdaMax} ∪ {ω | ¬ (Z ω).PosSemidef} := fun ω hω ↦ by
    by_cases hp : (Z ω).PosSemidef
    · exact Or.inl (by dsimp only [mem_ofPred_eq] at hω ⊢; rwa [hp.lambdaMax_eq_norm])
    · exact Or.inr hp
  have hle : μ.real {ω | t ≤ ‖Z ω‖} ≤ μ.real {ω | t ≤ (Z ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  exact hle.trans (intdim_markov_lambdaMax hZ_herm hψ_mono hψ_nonneg hint hψt)

/-- **Erratum counterexample for `lma:intdim-markov`** (`intdim.tex:37-50`): for `d = 1`,
deterministic Hermitian `Z = -1`, `ψ(x) = max x 0`, and `t = 1`, one has `P(‖Z‖ ≥ 1) = 1 > 0 =
(ψ 1)⁻¹ * E trace(ψ(Z))`. -/
theorem not_intdim_markov_norm_hermitian :
    let μ : Measure Unit := Measure.dirac ()
    let Z : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let ψ : ℝ → ℝ := fun x ↦ max x 0
    IsProbabilityMeasure μ ∧ (∀ ω, (Z ω).IsHermitian) ∧
      Monotone ψ ∧ (∀ x, 0 ≤ ψ x) ∧ 0 < ψ 1 ∧
      (ψ 1)⁻¹ * ∫ ω, (cfc ψ (Z ω)).trace ∂μ < μ.real {ω | (1 : ℝ) ≤ ‖Z ω‖} := by
  intro μ Z ψ
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hherm : ∀ ω, (Z ω).IsHermitian := fun _ ↦
    Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one.neg
  have hmono : Monotone ψ := fun _ _ h ↦ max_le_max_right 0 h
  have hnonneg : ∀ x, 0 ≤ ψ x := fun x ↦ le_max_right x 0
  have hψ1 : 0 < ψ 1 := by simp [ψ]
  have hcfc0 : cfc ψ (-1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    have hH : (-1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := Matrix.isHermitian_one.neg
    have hfin := (-1 : Matrix (Fin 1) (Fin 1) ℝ).finite_real_spectrum
    refine le_antisymm ?_ ?_
    · rw [← cfc_zero (R := ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ)]
      refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
      rw [hH.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      have heig : hH.eigenvalues i = -1 := by
        have htr := hH.trace_cfc (id : ℝ → ℝ)
        simp only [cfc_id' ℝ (-1 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.trace_neg, Matrix.trace_one,
          Fintype.card_fin, Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, id_eq,
          Finset.sum_singleton] at htr
        rw [Subsingleton.elim i 0]; exact htr.symm
      simp [ψ, heig]
    · rw [← cfc_zero (R := ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ)]
      exact cfc_mono (fun x _ ↦ hnonneg x) (hfin.continuousOn _) (hfin.continuousOn _)
  have hLHS : (ψ 1)⁻¹ * ∫ ω, (cfc ψ (Z ω)).trace ∂μ = 0 := by simp [Z, hcfc0]
  have hRHS : μ.real {ω | (1 : ℝ) ≤ ‖Z ω‖} = 1 := by
    have hnorm1 : ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [norm_neg, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
    simp only [Z, hnorm1, le_refl, Set.ofPred_true, Measure.real, measure_univ, ENNReal.toReal_one]
  exact ⟨hprob, hherm, hmono, hnonneg, hψ1, by linarith⟩

end IntdimMarkov

/-! ### 3. Convex Trace Bound via Intrinsic Dimension (`lma:intdim-cvx`) -/

section IntdimConvex

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Intrinsic-dimension convex trace bound (`lma:intdim-cvx`)**: for positive semidefinite `Z`
and `φ : ℝ → ℝ` convex on `[0, ‖Z‖]`,
`(cfc φ Z).trace ≤ intdim Z * φ ‖Z‖ + (card d - intdim Z) * φ 0`. -/
theorem intdim_cvx {Z : Matrix d d ℝ} (hZ : Z.PosSemidef)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 ‖Z‖) φ) :
    (cfc φ Z).trace ≤ intdim Z * φ ‖Z‖ + ((Fintype.card d : ℝ) - intdim Z) * φ 0 := by
  by_cases hZ0 : Z = 0
  · subst hZ0
    have hH : (0 : Matrix d d ℝ).IsHermitian := Matrix.isHermitian_zero
    rw [hH.trace_cfc φ, intdim_def]
    have heig (i : d) : hH.eigenvalues i = 0 := congrFun (hH.eigenvalues_eq_zero_iff.mpr rfl) i
    simp [heig, Finset.sum_const, nsmul_eq_mul]
  · have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
    have hH := hZ.isHermitian
    rw [hH.trace_cfc φ, intdim_def, hH.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hterm (i : d) :
        φ (hH.eigenvalues i) ≤
          (hH.eigenvalues i / ‖Z‖) * φ ‖Z‖ + (1 - hH.eigenvalues i / ‖Z‖) * φ 0 := by
      set lam := hH.eigenvalues i
      set t := lam / ‖Z‖
      have hlamM : lam ≤ ‖Z‖ := by rw [← hZ.lambdaMax_eq_norm]; exact hH.le_lambdaMax_eigenvalues i
      have ht0 : 0 ≤ t := div_nonneg (hZ.eigenvalues_nonneg i) hZpos.le
      have ht1 : t ≤ 1 := (div_le_one hZpos).mpr hlamM
      have hconv := hφ.2 (left_mem_Icc.mpr (norm_nonneg Z)) (right_mem_Icc.mpr (norm_nonneg Z))
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      have harg : (1 - t) • (0 : ℝ) + t • ‖Z‖ = lam := by
        simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [hZpos.ne']
      rw [harg] at hconv
      simp only [smul_eq_mul] at hconv
      linarith
    calc ∑ i : d, φ (hH.eigenvalues i)
        ≤ ∑ i : d, ((hH.eigenvalues i / ‖Z‖) * φ ‖Z‖ + (1 - hH.eigenvalues i / ‖Z‖) * φ 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : d, hH.eigenvalues i) / ‖Z‖ * φ ‖Z‖ +
            ((Fintype.card d : ℝ) - (∑ i : d, hH.eigenvalues i) / ‖Z‖) * φ 0 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **Zero-anchored corollary of `lma:intdim-cvx`**: when `φ 0 = 0`,
`(cfc φ Z).trace ≤ intdim Z * φ ‖Z‖`. -/
theorem intdim_cvx_of_zero {Z : Matrix d d ℝ} (hZ : Z.PosSemidef)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 ‖Z‖) φ) (hφ0 : φ 0 = 0) :
    (cfc φ Z).trace ≤ intdim Z * φ ‖Z‖ := by
  simpa [hφ0] using intdim_cvx hZ hφ

end IntdimConvex

/-! ### 4. Shared Helpers & Intrinsic-Dimension Matrix Hoeffding (`thm:hoef-intdim`) -/

section HoefIntdim

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype d] [DecidableEq d] in
private lemma isSymm_finsetSum_id {ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.isSymm_zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype d] [DecidableEq d] in
private lemma posSemidef_finsetSum_id {ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.PosSemidef.zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype d] [DecidableEq d] [IsProbabilityMeasure μ] in
private lemma aemeasurable_finsetSum_id {ι : Type*} [Finite d] {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hX_meas a).add ih

omit [IsProbabilityMeasure μ] in
private lemma isSymm_integral_id {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) : (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ
  rw [hT]; exact integral_congr_ae hf_symm

private lemma posSemidef_integral_id {f : Ω → Matrix d d ℝ} (hf_meas : AEMeasurable f μ)
    (hf_psd : ∀ᵐ ω ∂μ, (f ω).PosSemidef) {B : ℝ} (hf_bdd : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ B) :
    (∫ ω, f ω ∂μ).PosSemidef := by
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable B hf_bdd
  have hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm :=
    hf_psd.mono fun _ hω ↦ Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_integral_id hf_int hf_symm)) fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  change 0 ≤ L (∫ ω, f ω ∂μ)
  rw [(L.integral_comp_comm hf_int).symm]
  exact integral_nonneg_of_ae (hf_psd.mono fun _ hω ↦ hω.re_dotProduct_nonneg v)

private lemma exp_smul_eq_cfc_id {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    exp (c • A) = cfc (fun x : ℝ ↦ Real.exp (c * x)) A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcH : (c • A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isHermitian_iff_isSymm.mp hA).smul c)
  rw [← CFC.real_exp_eq_normedSpace_exp hcH.isSelfAdjoint,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint]
  simp only [smul_eq_mul]

private lemma cfc_exp_sub_one_eq_of_posSemidef {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) :
    cfc (fun x : ℝ ↦ max (Real.exp (η * x) - 1) 0) A = exp (η • A) - 1 := by
  have hH := hA.isHermitian
  have hfin := A.finite_real_spectrum
  have hcongr : cfc (fun x : ℝ ↦ max (Real.exp (η * x) - 1) 0) A =
      cfc (fun x : ℝ ↦ Real.exp (η * x) - 1) A := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact max_eq_left (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hη (hA.eigenvalues_nonneg i))))
  rw [hcongr,
    cfc_sub (fun x : ℝ ↦ Real.exp (η * x)) (fun _ : ℝ ↦ (1 : ℝ)) A
      (hfin.continuousOn _) (hfin.continuousOn _),
    ← exp_smul_eq_cfc_id hH η, cfc_const (1 : ℝ) A, map_one]

private lemma integrable_trace_exp_smul_sum_id {ι : Type*} {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (η : ℝ) :
    Integrable (fun ω ↦ (exp (η • ∑ i ∈ s, X i ω)).trace) μ := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hcont_exp : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := NormedSpace.exp_continuous
  have hcont_tr : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
  refine Integrable.of_bound
    ((hcont_tr.comp (hcont_exp.comp (continuous_const_smul η))).measurable.comp_aemeasurable
      (aemeasurable_finsetSum_id hX_meas s)).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (|η| * ((s.card : ℝ) * b))) ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm,
    (ae_ball_iff s.countable_toSet).mpr hX_bdd] with ω hsymm hbdd
  have hS_symm : (η • ∑ i ∈ s, X i ω).IsSymm := (isSymm_finsetSum_id hsymm).smul η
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

private lemma integrable_trace_exp_sub_one_sum {ι : Type*} {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (s : Finset ι)
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (η : ℝ) :
    Integrable (fun ω ↦ (exp (η • ∑ i ∈ s, X i ω) - 1).trace) μ :=
  ((integrable_trace_exp_smul_sum_id hX_meas hX_symm hX_bdd η).sub
    (integrable_const (1 : Matrix d d ℝ).trace)).congr
    (Filter.Eventually.of_forall fun _ ↦ (Matrix.trace_sub _ _).symm)

private lemma integral_trace_exp_sub_one_le_exp_sum {ι : Type*} {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) (s : Finset ι)
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef) {L : ℝ} (hL : 0 < L)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L) (η : ℝ) :
    ∫ ω, (exp (η • ∑ i ∈ s, X i ω) - 1).trace ∂μ ≤
      (exp (((Real.exp (η * L) - 1) / L) • ∑ i ∈ s, ∫ ω, X i ω ∂μ) - 1).trace := by
  classical
  set W : ι → Ω → Matrix d d ℝ := fun i ω ↦ η • X i ω
  have hW_ind : iIndepFun W μ := hX_ind.comp (fun _ M ↦ η • M) (fun _ ↦ measurable_const_smul η)
  have hW_m i : AEMeasurable (W i) μ := (hX_meas i).const_smul η
  have hX_symm i (hi : i ∈ s) : ∀ᵐ ω ∂μ, (X i ω).IsSymm :=
    (hX_psd i hi).mono fun _ hω ↦ Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have hW_s i (hi : i ∈ s) : ∀ᵐ ω ∂μ, (W i ω).IsSymm := (hX_symm i hi).mono fun _ hω ↦ hω.smul η
  have hW_b i (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ |η| * L :=
    (hX_bdd i hi).mono fun _ hω ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg η)
  have hmaster := Matrix.integral_trace_exp_add_sum_le hW_ind hW_m hW_s hW_b Matrix.isSymm_zero
  simp only [zero_add] at hmaster
  have hsum_le : ∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ) ≤
      ((Real.exp (η * L) - 1) / L) • ∑ i ∈ s, ∫ ω, X i ω ∂μ := by
    rw [Finset.smul_sum]
    exact Finset.sum_le_sum fun i hi ↦
      Matrix.cfc_log_integral_exp_smul_le_of_posSemidef (hX_meas i) (hX_psd i hi) hL
        (hX_bdd i hi) η
  have hsum_s : (∑ i ∈ s, cfc Real.log (∫ ω, exp (W i ω) ∂μ)).IsSymm :=
    isSymm_finsetSum_id fun _ _ ↦
      Matrix.isHermitian_iff_isSymm.mp
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hexp_int := integrable_trace_exp_smul_sum_id hX_meas hX_symm hX_bdd η
  have hrew : (fun ω ↦ (exp (η • ∑ i ∈ s, X i ω)).trace) =
      fun ω ↦ (exp (∑ i ∈ s, W i ω)).trace := by ext ω; simp [W, Finset.smul_sum]
  rw [show ∫ ω, (exp (η • ∑ i ∈ s, X i ω) - 1).trace ∂μ =
      (∫ ω, (exp (η • ∑ i ∈ s, X i ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace by
    simp_rw [Matrix.trace_sub]
    rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, one_smul],
    Matrix.trace_sub, hrew]
  exact sub_le_sub_right (hmaster.trans (Matrix.trace_exp_le_of_le_real hsum_s hsum_le)) _

/-- **Intrinsic-dimension Matrix Hoeffding / Chernoff upper tail (`thm:hoef-intdim`)**: for
mutually independent PSD random matrices `X i` (`i : Fin n`) with `‖X i ω‖ ≤ L` a.e.,
`E_S = ∑ i, ∫ X i ≠ 0`, and `0 < ε < 1`,
`μ.real {ω | (1 + ε) * ‖E_S‖ ≤ ‖∑ i, X i ω‖} ≤
  2 * intdim E_S * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L)`. -/
theorem hoef_intdim {n : ℕ} {L : ℝ} (hL : 0 < L)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    (hES : (∑ i : Fin n, ∫ ω, X i ω ∂μ) ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S_n : Ω → Matrix d d ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let E_S : Matrix d d ℝ := ∑ i : Fin n, ∫ ω, X i ω ∂μ
    μ.real {ω | (1 + ε) * ‖E_S‖ ≤ ‖S_n ω‖} ≤
      2 * intdim E_S * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L) := by
  intro S_n E_S
  have hne_d : Nonempty d := by
    by_contra h
    have : IsEmpty d := not_nonempty_iff.mp h
    exact hES (Subsingleton.elim _ _)
  have hES_psd : E_S.PosSemidef :=
    posSemidef_finsetSum_id fun i _ ↦ posSemidef_integral_id (hX_meas i) (hX_psd i) (hX_bdd i)
  have hES_norm_pos : 0 < ‖E_S‖ := norm_pos_iff.mpr hES
  have h1d : 1 ≤ intdim E_S := one_le_intdim hES_psd hES
  have h1ε_pos : 0 < 1 + ε := by linarith
  have h1ε_gt1 : 1 < 1 + ε := by linarith
  set η : ℝ := Real.log (1 + ε) / L
  have hη_pos : 0 < η := div_pos (Real.log_pos h1ε_gt1) hL
  set t : ℝ := (1 + ε) * ‖E_S‖
  have ht_pos : 0 < t := mul_pos h1ε_pos hES_norm_pos
  have hexp_ηt_id : Real.exp (η * t) = ((1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L) := by
    have hlog : Real.log (((1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L)) = η * t := by
      rw [Real.log_rpow (Real.rpow_pos_of_pos h1ε_pos _), Real.log_rpow h1ε_pos]
      simp only [η, t]
      ring
    rw [← hlog, Real.exp_log (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos h1ε_pos _) _)]
  by_cases hA : Real.exp (η * t) < 2
  · have hrpow_ge : (1 / 2 : ℝ) ≤ (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L) := by
      rw [Real.div_rpow (Real.exp_pos ε).le (Real.rpow_pos_of_pos h1ε_pos _).le, ← hexp_ηt_id]
      have hnum : (1 : ℝ) ≤ (Real.exp ε) ^ (‖E_S‖ / L) :=
        Real.one_le_rpow (Real.one_le_exp hε0.le) (div_nonneg hES_norm_pos.le hL.le)
      have hden_pos : 0 < Real.exp (η * t) := Real.exp_pos _
      calc (1 / 2 : ℝ) ≤ 1 / Real.exp (η * t) := by
            rw [one_div, one_div]; exact inv_anti₀ hden_pos hA.le
        _ ≤ (Real.exp ε) ^ (‖E_S‖ / L) / Real.exp (η * t) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
    calc μ.real {ω | (1 + ε) * ‖E_S‖ ≤ ‖S_n ω‖}
        ≤ 1 := measureReal_le_one
      _ = 2 * 1 * (1 / 2 : ℝ) := by norm_num
      _ ≤ 2 * intdim E_S * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L) := by
          have h1 : 2 * 1 * (1 / 2 : ℝ) ≤ 2 * intdim E_S * (1 / 2 : ℝ) := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hrpow_ge (by linarith))
  · push Not at hA
    set ψ : ℝ → ℝ := fun x ↦ max (Real.exp (η * x) - 1) 0
    have hψ_mono : Monotone ψ := fun x y hxy ↦
      max_le_max_right 0 (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hxy hη_pos.le)) 1)
    have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦ le_max_right _ _
    have hψt_eq : ψ t = Real.exp (η * t) - 1 :=
      max_eq_left (sub_nonneg.mpr (Real.one_le_exp (mul_pos hη_pos ht_pos).le))
    have hψt_pos : 0 < ψ t := by rw [hψt_eq]; linarith
    have hSn_psd : ∀ᵐ ω ∂μ, (S_n ω).PosSemidef := by
      filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin n)).countable_toSet).mpr
        fun i _ ↦ hX_psd i] with ω hω
      exact posSemidef_finsetSum_id fun i _ ↦ hω i (Finset.mem_univ i)
    have hX_symm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, (X i ω).IsSymm :=
      fun i _ ↦ (hX_psd i).mono fun _ hω ↦ Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
    have hint_exp := integrable_trace_exp_sub_one_sum hX_meas Finset.univ hX_symm
      (fun i _ ↦ hX_bdd i) η
    have hint_ψ : Integrable (fun ω ↦ (cfc ψ (S_n ω)).trace) μ :=
      hint_exp.congr (by filter_upwards [hSn_psd] with ω hω
                         rw [cfc_exp_sub_one_eq_of_posSemidef hω hη_pos.le])
    have hmarkov := intdim_markov_norm_of_posSemidef hSn_psd hψ_mono hψ_nonneg hint_ψ hψt_pos
    have hint_eq : ∫ ω, (cfc ψ (S_n ω)).trace ∂μ = ∫ ω, (exp (η • S_n ω) - 1).trace ∂μ :=
      integral_congr_ae (by filter_upwards [hSn_psd] with ω hω
                            rw [cfc_exp_sub_one_eq_of_posSemidef hω hη_pos.le])
    rw [hψt_eq, hint_eq] at hmarkov
    have hmgf := integral_trace_exp_sub_one_le_exp_sum hX_ind hX_meas Finset.univ
      (fun i _ ↦ hX_psd i) hL (fun i _ ↦ hX_bdd i) η
    have hc_eq : (Real.exp (η * L) - 1) / L = ε / L := by
      have hηL : η * L = Real.log (1 + ε) := div_mul_cancel₀ _ hL.ne'
      rw [hηL, Real.exp_log h1ε_pos]; ring
    set c : ℝ := ε / L
    have hc_pos : 0 < c := div_pos hε0 hL
    have hcvx : (exp (c • E_S) - 1).trace ≤ intdim E_S * (Real.exp (c * ‖E_S‖) - 1) := by
      have hfin := (c • E_S).finite_real_spectrum
      have _ : IsSelfAdjoint (c • E_S) := (hES_psd.smul hc_pos.le).isHermitian.isSelfAdjoint
      have hcfc_eq : exp (c • E_S) - 1 = cfc (fun x : ℝ ↦ Real.exp x - 1) (c • E_S) := by
        rw [cfc_sub Real.exp (fun _ : ℝ ↦ (1 : ℝ)) (c • E_S)
            (hfin.continuousOn _) (hfin.continuousOn _),
          cfc_const (1 : ℝ) (c • E_S), map_one, exp_smul_eq_cfc_id hES_psd.isHermitian c,
          ← cfc_comp_smul c Real.exp E_S Real.continuous_exp.continuousOn
            hES_psd.isHermitian.isSelfAdjoint]
        simp only [smul_eq_mul]
      have hconv_φ : ConvexOn ℝ (Set.Icc 0 ‖c • E_S‖) (fun x : ℝ ↦ Real.exp x - 1) :=
        (convexOn_exp.sub (concaveOn_const (1 : ℝ) convex_univ)).subset
          (Set.subset_univ _) (convex_Icc _ _)
      have hstep := intdim_cvx_of_zero (hES_psd.smul hc_pos.le) hconv_φ (by simp)
      rw [← hcfc_eq, intdim_smul_of_pos E_S hc_pos, norm_smul,
        Real.norm_of_nonneg hc_pos.le] at hstep
      exact hstep
    rw [hc_eq] at hmgf
    have hbound1 : μ.real {ω | t ≤ ‖S_n ω‖} ≤
        (Real.exp (η * t) - 1)⁻¹ * (intdim E_S * (Real.exp (c * ‖E_S‖) - 1)) :=
      hmarkov.trans (mul_le_mul_of_nonneg_left (hmgf.trans hcvx) (inv_nonneg.mpr (by linarith)))
    have hratio : (Real.exp (η * t) - 1)⁻¹ * (Real.exp (c * ‖E_S‖) - 1) ≤
        2 * Real.exp (-η * t + c * ‖E_S‖) := by
      have hden_pos : 0 < Real.exp (η * t) - 1 := by linarith
      have hexp_pos : 0 < Real.exp (η * t) := Real.exp_pos _
      have h1 : Real.exp (c * ‖E_S‖) - 1 ≤ Real.exp (c * ‖E_S‖) := by linarith
      have h3 : (Real.exp (η * t) - 1)⁻¹ * Real.exp (c * ‖E_S‖) ≤
          (2 * (Real.exp (η * t))⁻¹) * Real.exp (c * ‖E_S‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [inv_le_comm₀ hden_pos (mul_pos zero_lt_two (inv_pos.mpr hexp_pos))]
        have hinv : (2 * (Real.exp (η * t))⁻¹)⁻¹ = Real.exp (η * t) / 2 := by
          rw [mul_inv, inv_inv, div_eq_inv_mul]
        rw [hinv]; linarith
      calc (Real.exp (η * t) - 1)⁻¹ * (Real.exp (c * ‖E_S‖) - 1)
          ≤ (Real.exp (η * t) - 1)⁻¹ * Real.exp (c * ‖E_S‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hden_pos.le)
        _ ≤ 2 * (Real.exp (η * t))⁻¹ * Real.exp (c * ‖E_S‖) := h3
        _ = 2 * Real.exp (-η * t + c * ‖E_S‖) := by
            rw [Real.exp_add, neg_mul, Real.exp_neg, mul_assoc]
    have hrate : Real.exp (-η * t + c * ‖E_S‖) =
        (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L) := by
      have harg : -η * t + c * ‖E_S‖ =
          (ε - (1 + ε) * Real.log (1 + ε)) * (‖E_S‖ / L) := by simp only [η, t, c]; ring
      have hbase_pos : 0 < Real.exp ε / (1 + ε) ^ (1 + ε) :=
        div_pos (Real.exp_pos ε) (Real.rpow_pos_of_pos h1ε_pos _)
      have hlog : Real.log ((Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L)) =
          (ε - (1 + ε) * Real.log (1 + ε)) * (‖E_S‖ / L) := by
        rw [Real.log_rpow hbase_pos, Real.log_div (Real.exp_pos ε).ne'
            (Real.rpow_pos_of_pos h1ε_pos _).ne',
          Real.log_exp, Real.log_rpow h1ε_pos]
        ring
      rw [harg, ← hlog, Real.exp_log (Real.rpow_pos_of_pos hbase_pos _)]
    calc μ.real {ω | t ≤ ‖S_n ω‖}
        ≤ intdim E_S * ((Real.exp (η * t) - 1)⁻¹ * (Real.exp (c * ‖E_S‖) - 1)) :=
          hbound1.trans_eq (by ring)
      _ ≤ intdim E_S * (2 * Real.exp (-η * t + c * ‖E_S‖)) :=
          mul_le_mul_of_nonneg_left hratio (intdim_nonneg hES_psd)
      _ = 2 * intdim E_S * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (‖E_S‖ / L) := by
          rw [hrate]; ring

end HoefIntdim

/-! ### 5. Upper and Lower Intrinsic Dimensions (`updim`, `lowdim`) -/

section UpdimLowdim

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Upper intrinsic dimension** of `S : Matrix d d ℝ` (`intdim.tex:127`):
`(S - S.lambdaMin • 1).trace / (‖S‖ - S.lambdaMin)`. -/
def updim (S : Matrix d d ℝ) : ℝ :=
  (S - S.lambdaMin • (1 : Matrix d d ℝ)).trace / (‖S‖ - S.lambdaMin)

/-- **Lower intrinsic dimension** of `S : Matrix d d ℝ` (`intdim.tex:128`):
`(‖S‖ • 1 - S).trace / (‖S‖ - S.lambdaMin)`. -/
def lowdim (S : Matrix d d ℝ) : ℝ :=
  (‖S‖ • (1 : Matrix d d ℝ) - S).trace / (‖S‖ - S.lambdaMin)

theorem updim_def (S : Matrix d d ℝ) :
    updim S = (S - S.lambdaMin • (1 : Matrix d d ℝ)).trace / (‖S‖ - S.lambdaMin) := by
  unfold updim; rfl

theorem lowdim_def (S : Matrix d d ℝ) :
    lowdim S = (‖S‖ • (1 : Matrix d d ℝ) - S).trace / (‖S‖ - S.lambdaMin) := by
  unfold lowdim; rfl

/-- When `S.lambdaMin < ‖S‖`, `updim S + lowdim S = Fintype.card d`. -/
theorem updim_add_lowdim_eq_card {S : Matrix d d ℝ} (hgap : S.lambdaMin < ‖S‖) :
    updim S + lowdim S = (Fintype.card d : ℝ) := by
  have hden : ‖S‖ - S.lambdaMin ≠ 0 := sub_ne_zero.mpr hgap.ne'
  simp only [updim, lowdim, ← add_div, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]
  field_simp [hden]; ring

theorem lowdim_eq_card_sub_updim {S : Matrix d d ℝ} (hgap : S.lambdaMin < ‖S‖) :
    lowdim S = (Fintype.card d : ℝ) - updim S := by linarith [updim_add_lowdim_eq_card hgap]

private lemma nonempty_of_lambdaMin_lt_norm {S : Matrix d d ℝ} (hgap : S.lambdaMin < ‖S‖) :
    Nonempty d := by
  by_contra h
  have : IsEmpty d := not_nonempty_iff.mp h
  have h0 : S = 0 := Subsingleton.elim _ _
  simp [h0] at hgap

/-- For positive semidefinite `S` with `S.lambdaMin < ‖S‖`, `1 ≤ updim S`. -/
theorem one_le_updim {S : Matrix d d ℝ} (hS : S.PosSemidef) (hgap : S.lambdaMin < ‖S‖) :
    1 ≤ updim S := by
  have hne := nonempty_of_lambdaMin_lt_norm hgap
  have hH := hS.isHermitian
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  have hden : 0 < ‖S‖ - S.lambdaMin := sub_pos.mpr hgap
  rw [updim, one_le_div hden, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    hH.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hsum_eq : ∑ i : d, (hH.eigenvalues i - S.lambdaMin) =
      ∑ i : d, hH.eigenvalues i - S.lambdaMin * (Fintype.card d : ℝ) := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum_eq]
  have hi₀_eq : hH.eigenvalues i₀ - S.lambdaMin = ‖S‖ - S.lambdaMin := by
    rw [hi₀, hS.lambdaMax_eq_norm]
  exact hi₀_eq ▸ Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hH.lambdaMin_le_eigenvalues i))
    (Finset.mem_univ i₀)

/-- For positive semidefinite `S` with `S.lambdaMin < ‖S‖`, `1 ≤ lowdim S`. -/
theorem one_le_lowdim {S : Matrix d d ℝ} (hS : S.PosSemidef) (hgap : S.lambdaMin < ‖S‖) :
    1 ≤ lowdim S := by
  have hne := nonempty_of_lambdaMin_lt_norm hgap
  have hH := hS.isHermitian
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMin
  have hden : 0 < ‖S‖ - S.lambdaMin := sub_pos.mpr hgap
  rw [lowdim, one_le_div hden, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    hH.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hsum_eq : ∑ i : d, (‖S‖ - hH.eigenvalues i) =
      ‖S‖ * (Fintype.card d : ℝ) - ∑ i : d, hH.eigenvalues i := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum_eq]
  have hi₀_eq : ‖S‖ - hH.eigenvalues i₀ = ‖S‖ - S.lambdaMin := by rw [hi₀]
  exact hi₀_eq ▸ Finset.single_le_sum (f := fun i : d ↦ ‖S‖ - hH.eigenvalues i)
    (fun i _ ↦ sub_nonneg.mpr ((hH.le_lambdaMax_eigenvalues i).trans_eq hS.lambdaMax_eq_norm))
    (Finset.mem_univ i₀)

theorem updim_le_card_sub_one {S : Matrix d d ℝ} (hS : S.PosSemidef) (hgap : S.lambdaMin < ‖S‖) :
    updim S ≤ (Fintype.card d : ℝ) - 1 := by
  linarith [updim_add_lowdim_eq_card hgap, one_le_lowdim hS hgap]

theorem lowdim_le_card_sub_one {S : Matrix d d ℝ} (hS : S.PosSemidef) (hgap : S.lambdaMin < ‖S‖) :
    lowdim S ≤ (Fintype.card d : ℝ) - 1 := by
  linarith [updim_add_lowdim_eq_card hgap, one_le_updim hS hgap]

theorem updim_smul_of_pos {S : Matrix d d ℝ} (hS : S.IsSymm) {c : ℝ} (hc : 0 < c) :
    updim (c • S) = updim S := by
  simp only [updim, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hc.le, hS.lambdaMin_smul hc.le]
  calc (c * S.trace - c * S.lambdaMin * (Fintype.card d : ℝ)) / (c * ‖S‖ - c * S.lambdaMin)
      = (c * (S.trace - S.lambdaMin * (Fintype.card d : ℝ))) / (c * (‖S‖ - S.lambdaMin)) := by ring
    _ = (S.trace - S.lambdaMin * (Fintype.card d : ℝ)) / (‖S‖ - S.lambdaMin) :=
        mul_div_mul_left _ _ hc.ne'

theorem lowdim_smul_of_pos {S : Matrix d d ℝ} (hS : S.IsSymm) {c : ℝ} (hc : 0 < c) :
    lowdim (c • S) = lowdim S := by
  simp only [lowdim, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hc.le, hS.lambdaMin_smul hc.le]
  calc (c * ‖S‖ * (Fintype.card d : ℝ) - c * S.trace) / (c * ‖S‖ - c * S.lambdaMin)
      = (c * (‖S‖ * (Fintype.card d : ℝ) - S.trace)) / (c * (‖S‖ - S.lambdaMin)) := by ring
    _ = (‖S‖ * (Fintype.card d : ℝ) - S.trace) / (‖S‖ - S.lambdaMin) :=
        mul_div_mul_left _ _ hc.ne'

end UpdimLowdim

/-! ### 6. Refined Convex Trace Bound (`lma:updim-cvx`) -/

section UpdimConvex

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Refined convex trace bound (`lma:updim-cvx`, first assertion)**: for positive semidefinite
`Z` with `Z.lambdaMin < ‖Z‖` and `φ` convex on `[0, ‖Z‖]`,
`(cfc φ Z).trace ≤ updim Z * φ ‖Z‖ + lowdim Z * φ Z.lambdaMin`. -/
theorem updim_cvx {Z : Matrix d d ℝ} (hZ : Z.PosSemidef) (hgap : Z.lambdaMin < ‖Z‖)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 ‖Z‖) φ) :
    (cfc φ Z).trace ≤ updim Z * φ ‖Z‖ + lowdim Z * φ Z.lambdaMin := by
  have hH := hZ.isHermitian
  have hden : 0 < ‖Z‖ - Z.lambdaMin := sub_pos.mpr hgap
  have hlmin_mem : Z.lambdaMin ∈ Set.Icc 0 ‖Z‖ := ⟨hZ.lambdaMin_nonneg, hgap.le⟩
  have hnorm_mem : ‖Z‖ ∈ Set.Icc 0 ‖Z‖ := right_mem_Icc.mpr (norm_nonneg Z)
  simp only [hH.trace_cfc φ, updim, lowdim, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, hH.trace_eq_sum_eigenvalues, RCLike.ofReal_real_eq_id, id_eq]
  have hterm (i : d) :
      φ (hH.eigenvalues i) ≤
        ((hH.eigenvalues i - Z.lambdaMin) / (‖Z‖ - Z.lambdaMin)) * φ ‖Z‖ +
          ((‖Z‖ - hH.eigenvalues i) / (‖Z‖ - Z.lambdaMin)) * φ Z.lambdaMin := by
    set lam := hH.eigenvalues i
    set a := (‖Z‖ - lam) / (‖Z‖ - Z.lambdaMin)
    set b := (lam - Z.lambdaMin) / (‖Z‖ - Z.lambdaMin)
    have hlam_lo : Z.lambdaMin ≤ lam := hH.lambdaMin_le_eigenvalues i
    have hlam_hi : lam ≤ ‖Z‖ := by rw [← hZ.lambdaMax_eq_norm]; exact hH.le_lambdaMax_eigenvalues i
    have hab : a + b = 1 := by
      simp only [a, b, ← add_div]; rw [sub_add_sub_cancel, div_self hden.ne']
    have hconv := hφ.2 hlmin_mem hnorm_mem
      (div_nonneg (sub_nonneg.mpr hlam_hi) hden.le)
      (div_nonneg (sub_nonneg.mpr hlam_lo) hden.le) hab
    have harg : a • Z.lambdaMin + b • ‖Z‖ = lam := by
      simp only [smul_eq_mul, a, b]; field_simp [hden.ne']; ring
    rw [harg] at hconv
    simp only [smul_eq_mul] at hconv
    linarith
  calc ∑ i : d, φ (hH.eigenvalues i)
      ≤ ∑ i : d, (((hH.eigenvalues i - Z.lambdaMin) / (‖Z‖ - Z.lambdaMin)) * φ ‖Z‖ +
          ((‖Z‖ - hH.eigenvalues i) / (‖Z‖ - Z.lambdaMin)) * φ Z.lambdaMin) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : d, hH.eigenvalues i - Z.lambdaMin * (Fintype.card d : ℝ)) /
            (‖Z‖ - Z.lambdaMin) * φ ‖Z‖ +
          (‖Z‖ * (Fintype.card d : ℝ) - ∑ i : d, hH.eigenvalues i) /
            (‖Z‖ - Z.lambdaMin) * φ Z.lambdaMin := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Tightness comparison (`lma:updim-cvx`, second assertion)**: `updim_cvx` is always at least
as tight as `intdim_cvx`. -/
theorem updim_cvx_le_intdim_cvx {Z : Matrix d d ℝ} (hZ : Z.PosSemidef) (hgap : Z.lambdaMin < ‖Z‖)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 ‖Z‖) φ) :
    updim Z * φ ‖Z‖ + lowdim Z * φ Z.lambdaMin ≤
      intdim Z * φ ‖Z‖ + ((Fintype.card d : ℝ) - intdim Z) * φ 0 := by
  have hZpos : 0 < ‖Z‖ := lt_of_le_of_lt hZ.lambdaMin_nonneg hgap
  have hden : ‖Z‖ - Z.lambdaMin ≠ 0 := sub_ne_zero.mpr hgap.ne'
  have hlow0 : 0 ≤ lowdim Z := zero_le_one.trans (one_le_lowdim hZ hgap)
  set t := Z.lambdaMin / ‖Z‖
  have ht0 : 0 ≤ t := div_nonneg hZ.lambdaMin_nonneg hZpos.le
  have ht1 : t ≤ 1 := (div_le_one hZpos).mpr hgap.le
  have hconv := hφ.2 (left_mem_Icc.mpr (norm_nonneg Z)) (right_mem_Icc.mpr (norm_nonneg Z))
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have harg : (1 - t) • (0 : ℝ) + t • ‖Z‖ = Z.lambdaMin := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [hZpos.ne']
  rw [harg] at hconv
  simp only [smul_eq_mul] at hconv
  have hcoeff1 : updim Z + lowdim Z * t = intdim Z := by
    simp only [updim, lowdim, intdim_def, t, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
    field_simp [hden, hZpos.ne']; ring
  have hcoeff0 : lowdim Z * (1 - t) = (Fintype.card d : ℝ) - intdim Z := by
    linarith [updim_add_lowdim_eq_card hgap]
  calc updim Z * φ ‖Z‖ + lowdim Z * φ Z.lambdaMin
      ≤ updim Z * φ ‖Z‖ + lowdim Z * ((1 - t) * φ 0 + t * φ ‖Z‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hconv hlow0) _
    _ = (updim Z + lowdim Z * t) * φ ‖Z‖ + (lowdim Z * (1 - t)) * φ 0 := by ring
    _ = intdim Z * φ ‖Z‖ + ((Fintype.card d : ℝ) - intdim Z) * φ 0 := by rw [hcoeff1, hcoeff0]

end UpdimConvex

/-! ### 7. Refined Intrinsic Matrix Chernoff (`thm:chernoff-matrix-int`) -/

section ChernoffMatrixInt

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma exp_convexOn (c : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (c * x)) := by
  simpa [Function.comp_def] using convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ c)

private lemma chernoff_setup {n : ℕ} {L : ℝ} {X : Fin n → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {E₁ : Matrix d d ℝ} (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = E₁)
    (hES_min : 0 < ((n : ℝ) • E₁).lambdaMin) :
    Nonempty d ∧ 0 < (n : ℝ) ∧ E₁.PosSemidef := by
  have hne_d : Nonempty d := by
    by_contra h
    have : IsEmpty d := not_nonempty_iff.mp h
    simp only [Matrix.lambdaMin_empty, lt_self_iff_false] at hES_min
  have hn_ne : (n : ℝ) ≠ 0 := by
    intro hn0; simp only [hn0, zero_smul, Matrix.lambdaMin_zero, lt_self_iff_false] at hES_min
  have hn_pos : 0 < (n : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn_ne)
  have h0 : 0 < n := Nat.cast_pos.mp hn_pos
  have hE₁_psd : E₁.PosSemidef := by
    simpa only [hX_mean ⟨0, h0⟩] using
      posSemidef_integral_id (hX_meas ⟨0, h0⟩) (hX_psd ⟨0, h0⟩) (hX_bdd ⟨0, h0⟩)
  exact ⟨hne_d, hn_pos, hE₁_psd⟩

private lemma chernoff_matrix_int_trace_mgf_le {n : ℕ} {L : ℝ} (hL : 0 < L)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {E₁ : Matrix d d ℝ} (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = E₁)
    (hES_min : 0 < ((n : ℝ) • E₁).lambdaMin)
    (hES_gap : ((n : ℝ) • E₁).lambdaMin < ‖(n : ℝ) • E₁‖) (η : ℝ) :
    let E_S : Matrix d d ℝ := (n : ℝ) • E₁
    let g : ℝ := (Real.exp (η * L) - 1) / L
    (exp (∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace ≤
      updim E_S * Real.exp (g * ‖E_S‖) + lowdim E_S * Real.exp (g * E_S.lambdaMin) := by
  intro E_S g
  obtain ⟨_, hn_pos, hE₁_psd⟩ := chernoff_setup hX_meas hX_psd hX_bdd hX_mean hES_min
  have hES_psd : E_S.PosSemidef := hE₁_psd.smul hn_pos.le
  have hES_eq_sum : ∑ i : Fin n, ∫ ω, X i ω ∂μ = E_S := by
    simp only [E_S, hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hsum_le : ∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ) ≤ g • E_S := by
    rw [← hES_eq_sum, Finset.smul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      Matrix.cfc_log_integral_exp_smul_le_of_posSemidef (hX_meas i) (hX_psd i) hL (hX_bdd i) η
  have hsum_s : (∑ i : Fin n, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ)).IsSymm :=
    isSymm_finsetSum_id fun _ _ ↦
      Matrix.isHermitian_iff_isSymm.mp
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have htr_le := trace_exp_le_of_le hsum_s hsum_le
  rw [exp_smul_eq_cfc_id hES_psd.isHermitian g] at htr_le
  exact htr_le.trans
    (updim_cvx hES_psd hES_gap ((exp_convexOn g).subset (Set.subset_univ _) (convex_Icc _ _)))

/-- **Refined intrinsic Matrix Chernoff lower-tail bound (`thm:chernoff-matrix-int`, lower tail)**:
for mutually independent PSD random matrices `X i` (`i : Fin n`) with common expectation `E₁`,
`‖X i ω‖ ≤ L` a.e., `E_S = n • E₁` with `0 < E_S.lambdaMin < ‖E_S‖`, condition number
`κ = ‖E_S‖ / E_S.lambdaMin`, and `0 < ε < 1`,
`μ.real {ω | (S_n ω).lambdaMin ≤ (1 - ε) * E_S.lambdaMin} ≤
  d_tilde_min * (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ ((n : ℝ) * E₁.lambdaMin / L)`. -/
theorem chernoff_matrix_int_lambdaMin {n : ℕ} {L : ℝ} (hL : 0 < L)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {E₁ : Matrix d d ℝ} (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = E₁)
    (hES_min : 0 < ((n : ℝ) • E₁).lambdaMin)
    (hES_gap : ((n : ℝ) • E₁).lambdaMin < ‖(n : ℝ) • E₁‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S_n : Ω → Matrix d d ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let E_S : Matrix d d ℝ := (n : ℝ) • E₁
    let κ : ℝ := ‖E_S‖ / E_S.lambdaMin
    let d_tilde_min : ℝ :=
      lowdim E_S + updim E_S * Real.exp (-(n : ℝ) * ε * E₁.lambdaMin * (κ - 1) / L)
    μ.real {ω | (S_n ω).lambdaMin ≤ (1 - ε) * E_S.lambdaMin} ≤
      d_tilde_min * (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ ((n : ℝ) * E₁.lambdaMin / L) := by
  intro S_n E_S κ d_tilde_min
  obtain ⟨hne_d, hn_pos, hE₁_psd⟩ := chernoff_setup hX_meas hX_psd hX_bdd hX_mean hES_min
  have hES_min_eq : E_S.lambdaMin = (n : ℝ) * E₁.lambdaMin := by
    simp only [E_S]
    exact (Matrix.isHermitian_iff_isSymm.mp hE₁_psd.isHermitian).lambdaMin_smul hn_pos.le
  have hES_norm_eq : ‖E_S‖ = (n : ℝ) * ‖E₁‖ := by
    simp only [E_S, norm_smul, Real.norm_of_nonneg hn_pos.le]
  have hE₁_min_pos : 0 < E₁.lambdaMin := by
    rw [hES_min_eq] at hES_min; exact (mul_pos_iff_of_pos_left hn_pos).mp hES_min
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  set η : ℝ := Real.log (1 - ε) / L
  have hη_neg : η < 0 := div_neg_of_neg_of_pos (Real.log_neg h1ε_pos h1ε_lt1) hL
  set t : ℝ := (1 - ε) * E_S.lambdaMin
  have hX_symm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, (X i ω).IsSymm := fun i _ ↦
    (hX_psd i).mono fun _ hω ↦ Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have hmaster := master_bound_lambdaMin_of_neg hX_ind hX_meas hX_symm (fun i _ ↦ hX_bdd i) t hη_neg
  have hmgf := chernoff_matrix_int_trace_mgf_le hL hX_meas hX_psd hX_bdd hX_mean hES_min hES_gap η
  set g : ℝ := (Real.exp (η * L) - 1) / L
  have hg_eq : g = -ε / L := by
    have hηL : η * L = Real.log (1 - ε) := div_mul_cancel₀ _ hL.ne'
    simp only [g, hηL, Real.exp_log h1ε_pos]; ring
  have hfactor : updim E_S * Real.exp (g * ‖E_S‖) + lowdim E_S * Real.exp (g * E_S.lambdaMin) =
      d_tilde_min * Real.exp (g * E_S.lambdaMin) := by
    have hexp_split : Real.exp (g * ‖E_S‖) =
        Real.exp (g * (‖E_S‖ - E_S.lambdaMin)) * Real.exp (g * E_S.lambdaMin) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_arg : g * (‖E_S‖ - E_S.lambdaMin) =
        -(n : ℝ) * ε * E₁.lambdaMin * (κ - 1) / L := by
      simp only [hg_eq, κ, hES_norm_eq, hES_min_eq]
      field_simp [hn_pos.ne', hE₁_min_pos.ne', hL.ne']
    rw [hexp_split, hexp_arg]; simp only [d_tilde_min]; ring
  have hrate : Real.exp (-η * t) * Real.exp (g * E_S.lambdaMin) =
      (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ ((n : ℝ) * E₁.lambdaMin / L) := by
    have harg : -η * t + g * E_S.lambdaMin =
        (-ε - (1 - ε) * Real.log (1 - ε)) * ((n : ℝ) * E₁.lambdaMin / L) := by
      simp only [η, t, hg_eq, hES_min_eq]; ring
    have hbase_pos : 0 < Real.exp (-ε) / (1 - ε) ^ (1 - ε) :=
      div_pos (Real.exp_pos (-ε)) (Real.rpow_pos_of_pos h1ε_pos _)
    have hlog : Real.log ((Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ ((n : ℝ) * E₁.lambdaMin / L)) =
        (-ε - (1 - ε) * Real.log (1 - ε)) * ((n : ℝ) * E₁.lambdaMin / L) := by
      rw [Real.log_rpow hbase_pos, Real.log_div (Real.exp_pos (-ε)).ne'
          (Real.rpow_pos_of_pos h1ε_pos _).ne', Real.log_exp, Real.log_rpow h1ε_pos]; ring
    rw [← Real.exp_add, harg, ← hlog, Real.exp_log (Real.rpow_pos_of_pos hbase_pos _)]
  calc μ.real {ω | (S_n ω).lambdaMin ≤ (1 - ε) * E_S.lambdaMin}
      ≤ Real.exp (-η * t) * (d_tilde_min * Real.exp (g * E_S.lambdaMin)) :=
        hmaster.trans (mul_le_mul_of_nonneg_left (hmgf.trans_eq hfactor) (Real.exp_pos _).le)
    _ = d_tilde_min * (Real.exp (-η * t) * Real.exp (g * E_S.lambdaMin)) := by ring
    _ = d_tilde_min * (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ ((n : ℝ) * E₁.lambdaMin / L) := by
        rw [hrate]

/-- **Refined intrinsic Matrix Chernoff upper-tail bound (`thm:chernoff-matrix-int`, upper tail)**:
for mutually independent PSD random matrices `X i` (`i : Fin n`) with common expectation `E₁`,
`‖X i ω‖ ≤ L` a.e., `E_S = n • E₁` with `0 < E_S.lambdaMin < ‖E_S‖`, condition number
`κ = ‖E_S‖ / E_S.lambdaMin`, and `0 < ε < 1`,
`μ.real {ω | (1 + ε) * ‖E_S‖ ≤ ‖S_n ω‖} ≤
  d_tilde_max * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ ((n : ℝ) * ‖E₁‖ / L)`. -/
theorem chernoff_matrix_int_norm {n : ℕ} {L : ℝ} (hL : 0 < L)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {E₁ : Matrix d d ℝ} (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = E₁)
    (hES_min : 0 < ((n : ℝ) • E₁).lambdaMin)
    (hES_gap : ((n : ℝ) • E₁).lambdaMin < ‖(n : ℝ) • E₁‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S_n : Ω → Matrix d d ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let E_S : Matrix d d ℝ := (n : ℝ) • E₁
    let κ : ℝ := ‖E_S‖ / E_S.lambdaMin
    let d_tilde_max : ℝ :=
      updim E_S + lowdim E_S * Real.exp (-(n : ℝ) * ε * ‖E₁‖ * (1 - κ⁻¹) / L)
    μ.real {ω | (1 + ε) * ‖E_S‖ ≤ ‖S_n ω‖} ≤
      d_tilde_max * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ ((n : ℝ) * ‖E₁‖ / L) := by
  intro S_n E_S κ d_tilde_max
  obtain ⟨hne_d, hn_pos, hE₁_psd⟩ := chernoff_setup hX_meas hX_psd hX_bdd hX_mean hES_min
  have hES_min_eq : E_S.lambdaMin = (n : ℝ) * E₁.lambdaMin := by
    simp only [E_S]
    exact (Matrix.isHermitian_iff_isSymm.mp hE₁_psd.isHermitian).lambdaMin_smul hn_pos.le
  have hES_norm_eq : ‖E_S‖ = (n : ℝ) * ‖E₁‖ := by
    simp only [E_S, norm_smul, Real.norm_of_nonneg hn_pos.le]
  have hES_norm_pos : 0 < ‖E_S‖ := hES_min.trans hES_gap
  have hE₁_norm_pos : 0 < ‖E₁‖ := by
    rw [hES_norm_eq] at hES_norm_pos; exact (mul_pos_iff_of_pos_left hn_pos).mp hES_norm_pos
  have h1ε_pos : 0 < 1 + ε := by linarith
  have h1ε_gt1 : 1 < 1 + ε := by linarith
  set η : ℝ := Real.log (1 + ε) / L
  have hη_pos : 0 < η := div_pos (Real.log_pos h1ε_gt1) hL
  set t : ℝ := (1 + ε) * ‖E_S‖
  have hSn_psd : ∀ᵐ ω ∂μ, (S_n ω).PosSemidef := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin n)).countable_toSet).mpr
      fun i _ ↦ hX_psd i] with ω hω
    exact posSemidef_finsetSum_id fun i _ ↦ hω i (Finset.mem_univ i)
  have hX_symm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, (X i ω).IsSymm := fun i _ ↦
    (hX_psd i).mono fun _ hω ↦ Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have hnorm_le_lmax : μ.real {ω | t ≤ ‖S_n ω‖} ≤ μ.real {ω | t ≤ (S_n ω).lambdaMax} := by
    have hnull : μ.real {ω | ¬ (S_n ω).PosSemidef} = 0 := by
      rw [Measure.real, ae_iff.mp hSn_psd, ENNReal.toReal_zero]
    have hsub : {ω | t ≤ ‖S_n ω‖} ⊆
        {ω | t ≤ (S_n ω).lambdaMax} ∪ {ω | ¬ (S_n ω).PosSemidef} := fun ω hω ↦ by
      by_cases hp : (S_n ω).PosSemidef
      · exact Or.inl (by dsimp only [mem_ofPred_eq] at hω ⊢; rwa [hp.lambdaMax_eq_norm])
      · exact Or.inr hp
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hmaster := hnorm_le_lmax.trans
    (master_bound_lambdaMax_of_pos hX_ind hX_meas hX_symm (fun i _ ↦ hX_bdd i) t hη_pos)
  have hmgf := chernoff_matrix_int_trace_mgf_le hL hX_meas hX_psd hX_bdd hX_mean hES_min hES_gap η
  set g : ℝ := (Real.exp (η * L) - 1) / L
  have hg_eq : g = ε / L := by
    have hηL : η * L = Real.log (1 + ε) := div_mul_cancel₀ _ hL.ne'
    simp only [g, hηL, Real.exp_log h1ε_pos]; ring
  have hfactor : updim E_S * Real.exp (g * ‖E_S‖) + lowdim E_S * Real.exp (g * E_S.lambdaMin) =
      d_tilde_max * Real.exp (g * ‖E_S‖) := by
    have hexp_split : Real.exp (g * E_S.lambdaMin) =
        Real.exp (g * (E_S.lambdaMin - ‖E_S‖)) * Real.exp (g * ‖E_S‖) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_arg : g * (E_S.lambdaMin - ‖E_S‖) =
        -(n : ℝ) * ε * ‖E₁‖ * (1 - κ⁻¹) / L := by
      simp only [hg_eq, κ, hES_norm_eq, hES_min_eq]
      field_simp [hn_pos.ne', hE₁_norm_pos.ne', hL.ne']; ring
    rw [hexp_split, hexp_arg]; simp only [d_tilde_max]; ring
  have hrate : Real.exp (-η * t) * Real.exp (g * ‖E_S‖) =
      (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ ((n : ℝ) * ‖E₁‖ / L) := by
    have harg : -η * t + g * ‖E_S‖ =
        (ε - (1 + ε) * Real.log (1 + ε)) * ((n : ℝ) * ‖E₁‖ / L) := by
      simp only [η, t, hg_eq, hES_norm_eq]; ring
    have hbase_pos : 0 < Real.exp ε / (1 + ε) ^ (1 + ε) :=
      div_pos (Real.exp_pos ε) (Real.rpow_pos_of_pos h1ε_pos _)
    have hlog : Real.log ((Real.exp ε / (1 + ε) ^ (1 + ε)) ^ ((n : ℝ) * ‖E₁‖ / L)) =
        (ε - (1 + ε) * Real.log (1 + ε)) * ((n : ℝ) * ‖E₁‖ / L) := by
      rw [Real.log_rpow hbase_pos, Real.log_div (Real.exp_pos ε).ne'
          (Real.rpow_pos_of_pos h1ε_pos _).ne',
        Real.log_exp, Real.log_rpow h1ε_pos]
      ring
    rw [← Real.exp_add, harg, ← hlog, Real.exp_log (Real.rpow_pos_of_pos hbase_pos _)]
  calc μ.real {ω | (1 + ε) * ‖E_S‖ ≤ ‖S_n ω‖}
      ≤ Real.exp (-η * t) * (d_tilde_max * Real.exp (g * ‖E_S‖)) :=
        hmaster.trans (mul_le_mul_of_nonneg_left (hmgf.trans_eq hfactor) (Real.exp_pos _).le)
    _ = d_tilde_max * (Real.exp (-η * t) * Real.exp (g * ‖E_S‖)) := by ring
    _ = d_tilde_max * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ ((n : ℝ) * ‖E₁‖ / L) := by
        rw [hrate]

end ChernoffMatrixInt

/-! ### 8. Refined Intrinsic Matrix Bernstein (`intdim.tex:233-264`) -/

section BernsteinMatrixInt

variable {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma exp_mul_le_trace_exp_bern [Nonempty d] {A : Matrix d d ℝ} (hA : A.IsHermitian)
    {η s : ℝ} (hη : 0 ≤ η) (hs : s ≤ A.lambdaMax) :
    Real.exp (η * s) ≤ (exp (η • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [exp_smul_eq_cfc_id hA η, hA.trace_cfc]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hs) hη)).trans
    (Finset.single_le_sum (f := fun i : d ↦ Real.exp (η * hA.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))

/-- **Refined intrinsic Matrix Bernstein inequality (one-sided `lambdaMax`)**
(`intdim.tex:233-264`): for centered symmetric independent bounded random matrices `X i`
(`i : Fin n`, `‖X i ω‖ ≤ L` a.e.), PSD `V` with `(n : ℝ)⁻¹ • ∑ i, ∫ (X i) ^ 2 ≤ V`,
`0 < V.lambdaMin < ‖V‖`, condition number `κ = ‖V‖ / V.lambdaMin`, and
`Real.sqrt n * ‖V‖ + L / (3 * Real.sqrt n) < t ≤ 3 * Real.sqrt n * ‖V‖ / L`,
`μ.real {ω | Real.sqrt n * t ≤ (∑ i, X i ω).lambdaMax} ≤
  (updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4)) * Real.exp (-t ^ 2 / (4 * ‖V‖))`.
-/
theorem bernstein_matrix_int_lambdaMax {n : ℕ} {L : ℝ} (hL : 0 < L)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_psd : V.PosSemidef)
    (hV_le : (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ ≤ V)
    (hV_min : 0 < V.lambdaMin) (hV_gap : V.lambdaMin < ‖V‖)
    {t : ℝ} (ht_lo : Real.sqrt n * ‖V‖ + L / (3 * Real.sqrt n) < t)
    (ht_hi : t ≤ 3 * Real.sqrt n * ‖V‖ / L) :
    let S_n : Ω → Matrix d d ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let κ : ℝ := ‖V‖ / V.lambdaMin
    let d_tilde_exact : ℝ :=
      updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4)
    μ.real {ω | Real.sqrt n * t ≤ (S_n ω).lambdaMax} ≤
      d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖)) := by
  intro S_n κ d_tilde_exact
  have hne_d : Nonempty d := by
    by_contra h
    have : IsEmpty d := not_nonempty_iff.mp h
    simp at hV_min
  have hV_norm_pos : 0 < ‖V‖ := hV_min.trans hV_gap
  have hn_ne : (n : ℝ) ≠ 0 := by
    intro hn0
    have hsqrt0 : Real.sqrt n = 0 := by simp [hn0]
    rw [hsqrt0] at ht_lo ht_hi
    simp only [zero_mul, mul_zero, zero_div, zero_add, div_zero] at ht_lo ht_hi
    linarith
  have hn_pos : 0 < (n : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn_ne)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ht_pos : 0 < t := lt_trans (by positivity) ht_lo
  have hsum_V : ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ ≤ (n : ℝ) • V := by
    rw [Matrix.le_iff] at hV_le ⊢
    have hsmul := hV_le.smul hn_pos.le
    rwa [smul_sub, smul_smul, mul_inv_cancel₀ hn_ne, one_smul] at hsmul
  set s : ℝ := Real.sqrt n * t
  have hs_pos : 0 < s := mul_pos hsqrt_pos ht_pos
  set denom : ℝ := (n : ℝ) * ‖V‖ + L * s / 3
  have hdenom_pos : 0 < denom := by positivity
  set η : ℝ := s / denom
  have hη_pos : 0 < η := div_pos hs_pos hdenom_pos
  have hηL : η * L < 3 := by
    rw [show η * L = s * L / denom by simp only [η, div_mul_eq_mul_div], div_lt_iff₀ hdenom_pos]
    simp only [denom]
    linarith [mul_pos hn_pos hV_norm_pos]
  have hSn_symm : ∀ᵐ ω ∂μ, (S_n ω).IsSymm := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin n)).countable_toSet).mpr
      fun i _ ↦ hX_symm i] with ω hω
    exact isSymm_finsetSum_id fun i hi ↦ hω i hi
  have hexp_int := integrable_trace_exp_smul_sum_id (s := Finset.univ) hX_meas
    (fun i _ ↦ hX_symm i) (fun i _ ↦ hX_bdd i) η
  have hsub : {ω | s ≤ (S_n ω).lambdaMax} ⊆
      {ω | Real.exp (η * s) ≤ (exp (η • S_n ω)).trace} ∪ {ω | ¬ (S_n ω).IsSymm} := fun ω hω ↦ by
    by_cases hsy : (S_n ω).IsSymm
    · exact Or.inl (exp_mul_le_trace_exp_bern (Matrix.isHermitian_iff_isSymm.mpr hsy) hη_pos.le hω)
    · exact Or.inr hsy
  have hnull : μ.real {ω | ¬ (S_n ω).IsSymm} = 0 := by
    rw [Measure.real, ae_iff.mp hSn_symm, ENNReal.toReal_zero]
  have hmeas_le : μ.real {ω | s ≤ (S_n ω).lambdaMax} ≤
      μ.real {ω | Real.exp (η * s) ≤ (exp (η • S_n ω)).trace} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ (exp (η • S_n ω)).trace := by
    filter_upwards [hSn_symm] with ω hsy
    have hH := Matrix.isHermitian_iff_isSymm.mpr hsy
    rw [exp_smul_eq_cfc_id hH η, hH.trace_cfc]
    exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hmarkov : Real.exp (η * s) * μ.real {ω | s ≤ (S_n ω).lambdaMax} ≤
      ∫ ω, (exp (η • S_n ω)).trace ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg hnn hexp_int (Real.exp (η * s)))
  have hmgf := Matrix.integral_trace_exp_sum_sub_one_le hX_ind hX_meas
    (fun i _ ↦ hX_symm i) (fun i _ ↦ hX_mean i) (fun i _ ↦ hX_bdd i) hsum_V hη_pos.le hηL
  have htr_sub : ∫ ω, (exp (η • S_n ω) - 1).trace ∂μ =
      (∫ ω, (exp (η • S_n ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace := by
    simp_rw [Matrix.trace_sub]
    rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, one_smul]
  set g : ℝ := (n : ℝ) * (η ^ 2 / (2 * (1 - η * L / 3)))
  have hmgf_add : ∫ ω, (exp (η • S_n ω)).trace ∂μ ≤ (exp (g • V)).trace := by
    rw [htr_sub, Matrix.trace_sub, smul_smul, mul_comm _ (n : ℝ)] at hmgf
    linarith
  have hcvx : (exp (g • V)).trace ≤
      updim V * Real.exp (g * ‖V‖) + lowdim V * Real.exp (g * V.lambdaMin) := by
    rw [exp_smul_eq_cfc_id hV_psd.isHermitian g]
    exact updim_cvx hV_psd hV_gap ((exp_convexOn g).subset (Set.subset_univ _) (convex_Icc _ _))
  have h1sub : 1 - η * L / 3 = ((n : ℝ) * ‖V‖) / denom := by
    simp only [η, denom]; field_simp [hdenom_pos.ne']; ring
  have hg_simp : g = s ^ 2 / (2 * ‖V‖ * denom) := by
    simp only [g, η]; rw [h1sub]; field_simp [hdenom_pos.ne', hn_ne, hV_norm_pos.ne']
  have hexp_up : g * ‖V‖ - η * s = -(t ^ 2 / 2) / (‖V‖ + L * t / (3 * Real.sqrt n)) := by
    rw [hg_simp]
    simp only [η, denom, s]
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hdenom_pos.ne', hV_norm_pos.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  have hexp_lo : g * V.lambdaMin - η * s =
      (-(t ^ 2 / 2) / (‖V‖ + L * t / (3 * Real.sqrt n))) * (2 - κ⁻¹) := by
    rw [hg_simp]
    simp only [η, denom, s, κ]
    have hsq2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hdenom_pos.ne', hV_norm_pos.ne', hV_min.ne', hsqrt_pos.ne']
    ring_nf
    rw [hsq2]
    ring
  have hdenom_le : ‖V‖ + L * t / (3 * Real.sqrt n) ≤ 2 * ‖V‖ := by
    have h1 : L * t / (3 * Real.sqrt n) ≤ ‖V‖ := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hsqrt_pos)]
      have h2 := (le_div_iff₀ hL).mp ht_hi
      linarith
    linarith
  have hrate_ge : t ^ 2 / (4 * ‖V‖) ≤ (t ^ 2 / 2) / (‖V‖ + L * t / (3 * Real.sqrt n)) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hV_norm_pos) (by positivity)]
    nlinarith [sq_nonneg t]
  have hrate_low : (n : ℝ) * ‖V‖ / 4 ≤ t ^ 2 / (4 * ‖V‖) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hV_norm_pos)]
    have ht_gt : Real.sqrt n * ‖V‖ < t := by
      linarith [show 0 < L / (3 * Real.sqrt n) by positivity]
    have hsq2 : (Real.sqrt n * ‖V‖) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hsqrt_pos.le hV_norm_pos.le) ht_gt.le 2
    calc (n : ℝ) * ‖V‖ / 4 * (4 * ‖V‖) = (Real.sqrt n * ‖V‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
      _ ≤ t ^ 2 := hsq2
  have hκ_gt1 : 1 < κ := (one_lt_div hV_min).mpr hV_gap
  have h1κ_pos : 0 < 1 - κ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hκ_gt1)
  have h2κ_pos : 0 < 2 - κ⁻¹ := by linarith
  have hup_exp : Real.exp (g * ‖V‖ - η * s) ≤ Real.exp (-t ^ 2 / (4 * ‖V‖)) := by
    rw [hexp_up, neg_div, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hrate_ge)
  have hlo_exp : Real.exp (g * V.lambdaMin - η * s) ≤
      Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4) * Real.exp (-t ^ 2 / (4 * ‖V‖)) := by
    rw [← Real.exp_add, hexp_lo, neg_div, neg_div]
    refine Real.exp_le_exp.mpr ?_
    set r_exact := (t ^ 2 / 2) / (‖V‖ + L * t / (3 * Real.sqrt n))
    set r_quad := t ^ 2 / (4 * ‖V‖)
    calc -r_exact * (2 - κ⁻¹) ≤ -r_quad * (2 - κ⁻¹) :=
          mul_le_mul_of_nonneg_right (neg_le_neg hrate_ge) h2κ_pos.le
      _ = -r_quad * (1 - κ⁻¹) + -r_quad := by ring
      _ ≤ -(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4 + -r_quad := by
          have h1 : ((n : ℝ) * ‖V‖ / 4) * (1 - κ⁻¹) ≤ r_quad * (1 - κ⁻¹) :=
            mul_le_mul_of_nonneg_right hrate_low h1κ_pos.le
          linarith
  have hup_nn : 0 ≤ updim V := zero_le_one.trans (one_le_updim hV_psd hV_gap)
  have hlo_nn : 0 ≤ lowdim V := zero_le_one.trans (one_le_lowdim hV_psd hV_gap)
  have hprod : Real.exp (η * s) * μ.real {ω | s ≤ (S_n ω).lambdaMax} ≤
      Real.exp (η * s) * (d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖))) := by
    have hsplit : updim V * Real.exp (g * ‖V‖) + lowdim V * Real.exp (g * V.lambdaMin) =
        Real.exp (η * s) * (updim V * Real.exp (g * ‖V‖ - η * s) +
          lowdim V * Real.exp (g * V.lambdaMin - η * s)) := by
      simp only [Real.exp_sub, div_eq_inv_mul]
      ring_nf
      simp only [mul_inv_cancel_right₀ (Real.exp_pos (η * s)).ne']
    calc Real.exp (η * s) * μ.real {ω | s ≤ (S_n ω).lambdaMax}
        ≤ updim V * Real.exp (g * ‖V‖) + lowdim V * Real.exp (g * V.lambdaMin) :=
          hmarkov.trans (hmgf_add.trans hcvx)
      _ = Real.exp (η * s) * (updim V * Real.exp (g * ‖V‖ - η * s) +
            lowdim V * Real.exp (g * V.lambdaMin - η * s)) := hsplit
      _ ≤ Real.exp (η * s) * (updim V * Real.exp (-t ^ 2 / (4 * ‖V‖)) +
            lowdim V * (Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4) *
              Real.exp (-t ^ 2 / (4 * ‖V‖)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact add_le_add (mul_le_mul_of_nonneg_left hup_exp hup_nn)
            (mul_le_mul_of_nonneg_left hlo_exp hlo_nn)
      _ = Real.exp (η * s) * (d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖))) := by
          simp only [d_tilde_exact]; ring
  exact le_of_mul_le_mul_left hprod (Real.exp_pos _)

/-- **Refined intrinsic Matrix Bernstein inequality (two-sided operator norm)**
(`intdim.tex:233-264`):
`μ.real {ω | Real.sqrt n * t ≤ ‖∑ i, X i ω‖} ≤ 2 * d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖))`.
-/
theorem bernstein_matrix_int_norm {n : ℕ} {L : ℝ} (hL : 0 < L)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_psd : V.PosSemidef)
    (hV_le : (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ ≤ V)
    (hV_min : 0 < V.lambdaMin) (hV_gap : V.lambdaMin < ‖V‖)
    {t : ℝ} (ht_lo : Real.sqrt n * ‖V‖ + L / (3 * Real.sqrt n) < t)
    (ht_hi : t ≤ 3 * Real.sqrt n * ‖V‖ / L) :
    let S_n : Ω → Matrix d d ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let κ : ℝ := ‖V‖ / V.lambdaMin
    let d_tilde_exact : ℝ :=
      updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4)
    μ.real {ω | Real.sqrt n * t ≤ ‖S_n ω‖} ≤
      2 * d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖)) := by
  intro S_n κ d_tilde_exact
  have hpos := bernstein_matrix_int_lambdaMax hL hX_ind hX_meas hX_symm hX_mean hX_bdd
    hV_psd hV_le hV_min hV_gap ht_lo ht_hi
  have hneg := bernstein_matrix_int_lambdaMax (X := fun i ω ↦ -X i ω) hL
    (hX_ind.comp (fun _ A ↦ -A) (fun _ ↦ measurable_neg))
    (fun i ↦ (hX_meas i).neg)
    (fun i ↦ by filter_upwards [hX_symm i] with ω hω; exact hω.neg)
    (fun i ↦ by rw [integral_neg, hX_mean i, neg_zero])
    (fun i ↦ by filter_upwards [hX_bdd i] with ω hω; simpa only [norm_neg] using hω)
    hV_psd (by simpa only [neg_sq] using hV_le) hV_min hV_gap ht_lo ht_hi
  have hSn_symm : ∀ᵐ ω ∂μ, (S_n ω).IsSymm := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin n)).countable_toSet).mpr
      fun i _ ↦ hX_symm i] with ω hω
    exact isSymm_finsetSum_id fun i hi ↦ hω i hi
  have hsub : {ω | Real.sqrt n * t ≤ ‖S_n ω‖} ⊆
      ({ω | Real.sqrt n * t ≤ (S_n ω).lambdaMax} ∪
        {ω | Real.sqrt n * t ≤ (-(S_n ω)).lambdaMax}) ∪
      {ω | ¬ (S_n ω).IsSymm} := fun ω hω ↦ by
    by_cases hsy : (S_n ω).IsSymm
    · exact Or.inl (by
        dsimp only [mem_ofPred_eq] at hω ⊢
        rwa [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω)
    · exact Or.inr hsy
  have hnull : μ.real {ω | ¬ (S_n ω).IsSymm} = 0 := by
    rw [Measure.real, ae_iff.mp hSn_symm, ENNReal.toReal_zero]
  have hstep1 : μ.real {ω | Real.sqrt n * t ≤ ‖S_n ω‖} ≤
      μ.real ({ω | Real.sqrt n * t ≤ (S_n ω).lambdaMax} ∪
        {ω | Real.sqrt n * t ≤ (-(S_n ω)).lambdaMax}) :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hunion : μ.real {ω | Real.sqrt n * t ≤ ‖S_n ω‖} ≤
      μ.real {ω | Real.sqrt n * t ≤ (S_n ω).lambdaMax} +
        μ.real {ω | Real.sqrt n * t ≤ (∑ i : Fin n, -X i ω).lambdaMax} := by
    have h2 := hstep1.trans (measureReal_union_le _ _)
    rwa [show {ω | Real.sqrt n * t ≤ (-(S_n ω)).lambdaMax} =
        {ω | Real.sqrt n * t ≤ (∑ i : Fin n, -X i ω).lambdaMax} by
      ext ω; simp [S_n, Finset.sum_neg_distrib]] at h2
  calc μ.real {ω | Real.sqrt n * t ≤ ‖S_n ω‖}
      ≤ μ.real {ω | Real.sqrt n * t ≤ (S_n ω).lambdaMax} +
          μ.real {ω | Real.sqrt n * t ≤ (∑ i : Fin n, -X i ω).lambdaMax} := hunion
    _ ≤ d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖)) +
          d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖)) := add_le_add hpos hneg
    _ = 2 * d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖)) := by ring

/-- **Refined intrinsic Matrix Bernstein inequality under `1 / 4 ≤ ‖V‖`** (`intdim.tex:245`):
when `1 / 4 ≤ ‖V‖`, `d_tilde_exact ≤ updim V + lowdim V * Real.exp (-(n : ℝ) * (1 - κ⁻¹) / 16)`.
-/
theorem bernstein_matrix_int_norm_quarter {n : ℕ} {L : ℝ} (hL : 0 < L)
    {X : Fin n → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_psd : V.PosSemidef)
    (hV_le : (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ ≤ V)
    (hV_min : 0 < V.lambdaMin) (hV_gap : V.lambdaMin < ‖V‖)
    (hV_quarter : 1 / 4 ≤ ‖V‖)
    {t : ℝ} (ht_lo : Real.sqrt n * ‖V‖ + L / (3 * Real.sqrt n) < t)
    (ht_hi : t ≤ 3 * Real.sqrt n * ‖V‖ / L) :
    let S_n : Ω → Matrix d d ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let κ : ℝ := ‖V‖ / V.lambdaMin
    let d_tilde : ℝ :=
      updim V + lowdim V * Real.exp (-(n : ℝ) * (1 - κ⁻¹) / 16)
    μ.real {ω | Real.sqrt n * t ≤ ‖S_n ω‖} ≤
      2 * d_tilde * Real.exp (-t ^ 2 / (4 * ‖V‖)) := by
  intro S_n κ d_tilde
  have hbase := bernstein_matrix_int_norm hL hX_ind hX_meas hX_symm hX_mean hX_bdd
    hV_psd hV_le hV_min hV_gap ht_lo ht_hi
  have hκ_gt1 : 1 < κ := (one_lt_div hV_min).mpr hV_gap
  have h1κ_pos : 0 < 1 - κ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hκ_gt1)
  have hlo_nn : 0 ≤ lowdim V := zero_le_one.trans (one_le_lowdim hV_psd hV_gap)
  have hexp_le : Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4) ≤
      Real.exp (-(n : ℝ) * (1 - κ⁻¹) / 16) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (n : ℝ) * (1 / 4) * (1 - κ⁻¹) ≤ (n : ℝ) * ‖V‖ * (1 - κ⁻¹) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV_quarter (Nat.cast_nonneg n)) h1κ_pos.le
    linarith
  have hd_le : updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4) ≤ d_tilde := by
    simp only [d_tilde]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hexp_le hlo_nn) _
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd_le zero_le_two) (Real.exp_pos _).le)

private lemma diag_fin2_lambdaMin {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (Matrix.diagonal ![a, b]).lambdaMin = b := by
  have hpsd : (Matrix.diagonal ![a, b]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ by fin_cases j <;> simp [hb0.trans hba, hb0]
  have hH := hpsd.isHermitian
  refine le_antisymm ?_ ?_
  · have hle : (Matrix.diagonal ![a, b]).lambdaMin • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        Matrix.diagonal ![a, b] :=
      (hH.le_lambdaMin_iff_smul_one_le _).mp le_rfl
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![0, 1]
    simp only [RCLike.re_to_real, star_trivial, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.diagonal_apply_eq] at hq
    norm_num at hq; exact hq
  · rw [hH.le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
    have hsub : Matrix.diagonal ![a, b] - b • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![a - b, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hsub]
    refine Matrix.PosSemidef.diagonal fun j ↦ by fin_cases j <;> simp [sub_nonneg.mpr hba]

private lemma diag_fin2_norm {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ‖Matrix.diagonal ![a, b]‖ = a := by
  have ha : 0 ≤ a := hb.trans hba
  simp only [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg ha]; intro j; fin_cases j <;> simp [abs_of_nonneg, ha, hb, hba]
  · calc a = ‖(![a, b]) 0‖ := by simp [Real.norm_of_nonneg ha]
      _ ≤ ‖![a, b]‖ := norm_le_pi_norm (![a, b]) 0

/-- **Erratum counterexamples for unscaled Matrix Bernstein** (`intdim.tex:233-264`):
(a) replacing the threshold `Real.sqrt n * t` by `Real.sqrt t` fails on `Fin 2` for `n = 100`,
`L = 1`, `V = Matrix.diagonal ![1, 1 / 2]`, and `t = 20`;
(b) replacing `n * ‖V‖ / 4` by `n / 16` in `d_tilde` fails when `‖V‖ < 1 / 4` (e.g., `n = 16`,
`V = Matrix.diagonal ![1 / 16, 1 / 32]`). -/
theorem not_bernstein_matrix_int_unscaled :
    (∃ (n : ℕ) (L t : ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ),
      let Ω₀ := Fin n → Bool
      let μ₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
      let μ : Measure Ω₀ := Measure.pi fun _ : Fin n ↦ μ₀
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, Real.sqrt (1 / 2)]
      let X : Fin n → Ω₀ → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ω ↦ (if ω i then (1 : ℝ) else -1) • A
      let S_n : Ω₀ → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ ∑ i : Fin n, X i ω
      let κ : ℝ := ‖V‖ / V.lambdaMin
      let d_tilde_exact : ℝ :=
        updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4)
      0 < L ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
        (∀ i ω, (X i ω).IsSymm) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
        (∀ i ω, ‖X i ω‖ ≤ L) ∧ V.PosSemidef ∧
        (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ ≤ V ∧
        0 < V.lambdaMin ∧ V.lambdaMin < ‖V‖ ∧
        Real.sqrt n * ‖V‖ + L / (3 * Real.sqrt n) < t ∧
        t ≤ 3 * Real.sqrt n * ‖V‖ / L ∧
        2 * d_tilde_exact * Real.exp (-t ^ 2 / (4 * ‖V‖)) <
          μ.real {ω | Real.sqrt t ≤ ‖S_n ω‖}) ∧
    (let n : ℕ := 16
     let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 16, 1 / 32]
     let κ : ℝ := ‖V‖ / V.lambdaMin
     V.PosSemidef ∧ 0 < V.lambdaMin ∧ V.lambdaMin < ‖V‖ ∧ ‖V‖ < 1 / 4 ∧
       updim V + lowdim V * Real.exp (-(n : ℝ) * (1 - κ⁻¹) / 16) <
         updim V + lowdim V * Real.exp (-(n : ℝ) * ‖V‖ * (1 - κ⁻¹) / 4)) := by
  refine ⟨⟨100, 1, 20, Matrix.diagonal ![1, 1 / 2], ?_⟩, ?_⟩
  · intro Ω₀ μ₀ μ A X S_n κ d_tilde_exact
    have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
      simp only [μ₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat]
      exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
    have hμ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
    let r : Fin 100 → Ω₀ → ℝ := fun i ω ↦ if ω i then 1 else -1
    have hr_ind : iIndepFun r μ :=
      iIndepFun_pi (X := fun (_ : Fin 100) (b : Bool) ↦ if b then (1 : ℝ) else -1)
        (fun _ ↦ (measurable_of_finite _).aemeasurable)
    have hX_ind : iIndepFun X μ :=
      hr_ind.comp (fun _ c ↦ c • A) (fun _ ↦ measurable_id.smul_const A)
    have hX_symm : ∀ i ω, (X i ω).IsSymm := fun i ω ↦ (Matrix.isSymm_diagonal _).smul (r i ω)
    have hA_norm : ‖A‖ = 1 := diag_fin2_norm (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq Real.sqrt_one)
    have hX_bdd : ∀ i ω, ‖X i ω‖ ≤ 1 := fun i ω ↦ by
      have hr_abs : |r i ω| = 1 := by dsimp only [r]; split_ifs <;> norm_num
      change ‖r i ω • A‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, hr_abs, hA_norm, mul_one]
    have hr_mean : ∀ i, ∫ ω, r i ω ∂μ = 0 := fun i ↦ by
      have hmap : Measure.map (fun ω : Ω₀ ↦ ω i) μ = μ₀ :=
        (measurePreserving_eval (fun _ : Fin 100 ↦ μ₀) i).map_eq
      have hint_map := integral_map (μ := μ) (φ := fun ω : Ω₀ ↦ ω i)
        (measurable_pi_apply i).aemeasurable
        (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).aestronglyMeasurable
      change ∫ ω, (fun b : Bool ↦ if b then (1 : ℝ) else -1) (ω i) ∂μ = 0
      rw [← hint_map, hmap, integral_fintype, Fintype.sum_bool]
      · simp [μ₀]
      · exact Integrable.of_finite
    have hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
      change ∫ ω, r i ω • A ∂μ = 0; rw [integral_smul_const, hr_mean i, zero_smul]
    have hV_psd : (Matrix.diagonal ![(1 : ℝ), 1 / 2]).PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun j ↦ ?_; fin_cases j <;> norm_num
    have hV_norm : ‖Matrix.diagonal ![(1 : ℝ), 1 / 2]‖ = 1 :=
      diag_fin2_norm (by norm_num) (by norm_num)
    have hV_min : (Matrix.diagonal ![(1 : ℝ), 1 / 2]).lambdaMin = 1 / 2 :=
      diag_fin2_lambdaMin (by norm_num) (by norm_num)
    have hAsq : A ^ 2 = Matrix.diagonal ![(1 : ℝ), 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, A, Matrix.mul_apply, Fin.sum_univ_two]
      simpa using Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hV_le : ((100 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 100, ∫ ω, (X i ω) ^ 2 ∂μ ≤
        Matrix.diagonal ![(1 : ℝ), 1 / 2] := by
      have hsq_i (i : Fin 100) (ω : Ω₀) : (X i ω) ^ 2 = Matrix.diagonal ![(1 : ℝ), 1 / 2] := by
        have hr2 : (r i ω) ^ 2 = 1 := by dsimp only [r]; split_ifs <;> norm_num
        change (r i ω • A) ^ 2 = _; rw [smul_pow, hr2, one_smul, hAsq]
      simp_rw [hsq_i, integral_const, probReal_univ, one_smul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    have hsqrt100 : Real.sqrt (100 : ℕ) = 10 := by
      rw [Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlow_nn : 0 ≤ lowdim (Matrix.diagonal ![(1 : ℝ), 1 / 2]) :=
      zero_le_one.trans (one_le_lowdim hV_psd (by rw [hV_min, hV_norm]; norm_num))
    have hup_le : updim (Matrix.diagonal ![(1 : ℝ), 1 / 2]) ≤ 1 := by
      have h1 := updim_le_card_sub_one hV_psd (by rw [hV_min, hV_norm]; norm_num)
      simp only [Fintype.card_fin] at h1; linarith
    have hlow_le : lowdim (Matrix.diagonal ![(1 : ℝ), 1 / 2]) ≤ 1 := by
      have h1 := lowdim_le_card_sub_one hV_psd (by rw [hV_min, hV_norm]; norm_num)
      simp only [Fintype.card_fin] at h1; linarith
    have hd_le4 : 2 * d_tilde_exact ≤ 4 := by
      dsimp only [d_tilde_exact]
      have hexp_le1 : Real.exp (-((100 : ℕ) : ℝ) * ‖Matrix.diagonal ![(1 : ℝ), 1 / 2]‖ *
          (1 - κ⁻¹) / 4) ≤ 1 := by
        rw [Real.exp_le_one_iff]; dsimp only [κ]; rw [hV_norm, hV_min]; norm_num
      nlinarith
    have hLHS_le : 2 * d_tilde_exact *
        Real.exp (-(20 : ℝ) ^ 2 / (4 * ‖Matrix.diagonal ![(1 : ℝ), 1 / 2]‖)) ≤
        4 * Real.exp (-100) := by
      rw [hV_norm, show -(20 : ℝ) ^ 2 / (4 * 1) = -100 by norm_num]
      exact mul_le_mul_of_nonneg_right hd_le4 (Real.exp_pos _).le
    let ω₀ : Ω₀ := fun _ ↦ true
    have hω₀_mem : ω₀ ∈ {ω | Real.sqrt 20 ≤ ‖S_n ω‖} := by
      dsimp only [mem_ofPred_eq, S_n, X, ω₀]
      simp only [↓reduceIte, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hA_norm, mul_one, Nat.cast_ofNat, Real.norm_ofNat]
      calc Real.sqrt 20 ≤ Real.sqrt 25 := Real.sqrt_le_sqrt (by norm_num)
        _ = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ 100 := by norm_num
    have hsing : μ.real {ω₀} = (1 / 2 : ℝ) ^ 100 := by
      have hpi : ({ω₀} : Set Ω₀) = Set.univ.pi fun _ : Fin 100 ↦ ({true} : Set Bool) := by
        ext ω; exact ⟨fun h i _ ↦ congr_fun h i, fun h ↦ funext fun i ↦ h i trivial⟩
      rw [Measure.real, hpi, Measure.pi_pi]; simp [μ₀, ENNReal.toReal_pow]
    have hRHS_ge : (1 / 2 : ℝ) ^ 100 ≤ μ.real {ω | Real.sqrt 20 ≤ ‖S_n ω‖} := by
      rw [← hsing]; exact measureReal_mono (Set.singleton_subset_iff.mpr hω₀_mem)
    have hsep : 4 * Real.exp (-100) < (1 / 2 : ℝ) ^ 100 := by
      have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg zero_le_one 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h; linarith
      have he100 : Real.exp (-100) ≤ (3 / 8 : ℝ) ^ 100 := by
        rw [show (-100 : ℝ) = -((100 : ℕ) : ℝ) by norm_num, Real.exp_neg,
          show ((100 : ℕ) : ℝ) = ((100 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le)
          ((inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)) 100
      linarith [show 4 * (3 / 8 : ℝ) ^ 100 < (1 / 2 : ℝ) ^ 100 by norm_num]
    refine ⟨zero_lt_one, hμ, hX_ind, hX_symm, hX_mean, hX_bdd, hV_psd, hV_le,
      by rw [hV_min]; norm_num, by rw [hV_min, hV_norm]; norm_num,
      by rw [hsqrt100, hV_norm]; norm_num, by rw [hsqrt100, hV_norm]; norm_num,
      lt_of_le_of_lt hLHS_le (lt_of_lt_of_le hsep hRHS_ge)⟩
  · intro n V κ
    have hV_psd : V.PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun j ↦ ?_; fin_cases j <;> norm_num
    have hV_norm : ‖V‖ = 1 / 16 := diag_fin2_norm (by norm_num) (by norm_num)
    have hV_min : V.lambdaMin = 1 / 32 := diag_fin2_lambdaMin (by norm_num) (by norm_num)
    have hlow_pos : 0 < lowdim V := lt_of_lt_of_le zero_lt_one
      (one_le_lowdim hV_psd (by rw [hV_min, hV_norm]; norm_num))
    refine ⟨hV_psd, by rw [hV_min]; norm_num, by rw [hV_min, hV_norm]; norm_num,
      by rw [hV_norm]; norm_num, ?_⟩
    refine add_lt_add_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hlow_pos) _
    dsimp only [n, κ]; rw [hV_norm, hV_min]; norm_num

end BernsteinMatrixInt

end Papers.arxiv_2012_15726
