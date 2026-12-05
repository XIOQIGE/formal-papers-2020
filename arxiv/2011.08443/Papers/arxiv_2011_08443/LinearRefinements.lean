module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Farzaneh Pouladi Najafabadi and Hamid Reza Moradi, "Advanced Refinements of Numerical Radius
Inequalities", arXiv:2011.08443 (v1), https://arxiv.org/abs/2011.08443. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2011_08443.Preliminaries

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Linear Numerical Radius Refinements (Section 2, Part 1)

Formalization of Theorem 2.1, Example 2.1, Corollary 2.1, and Remark 2.1 from Najafabadi and Moradi,
*Advanced Refinements of Numerical Radius Inequalities* (`arXiv:2011.08443v1`):
1. Fixed-`v` El-Haddad–Kittaneh-type bound (eq. (2.2)) and repaired Theorem 2.1 (eq. (2.1)),
   replacing the paper's unattained `\min_{0 ≤ v ≤ 1}` with `sInf` over `Set.Icc 0 1`, together
   with attainment proofs for normal operators (at `v = 1 / 2`) and invertible operators, plus the
   `3 × 3` counterexample `[[0, 1, 0], [0, 0, 1/2], [0, 0, 0]]` showing non-attainment in general
   under unital CFC (`|T|^0 = 1`).
2. Example 2.1 (`A = [[0, 1, 0], [0, 0, 2], [0, 0, 0]]` on `EuclideanSpace ℂ (Fin 3)`): exact
   modulus norms, `1 / 2 * ‖|A| + |A^*|‖ = 3 / 2`, exact infimum/minimum `(1 + √17) / 4` attained at
   `v₀ = log ((-1 + √17) / 2) / log 4 ∈ (0, 1)`, and `1.28 < (1 + √17) / 4 < 1.29 < 3 / 2`.
3. Corollary 2.1 (Kittaneh block-sum refinement of Theorem 2.1) and Remark 2.1 (Cordes chain
   yielding Kittaneh's `1 / 2 * (‖A‖ + √‖A ^ 2‖)` bound).

## Main declarations

* `Papers.arxiv_2011_08443.numericalRadius_le_half_norm_rpow_modulus_add_sub`
* `Papers.arxiv_2011_08443.numericalRadius_le_half_sInf_norm_rpow_modulus_add`
* `Papers.arxiv_2011_08443.isMinOn_norm_rpow_modulus_add_of_isStarNormal`
* `Papers.arxiv_2011_08443.exists_isMinOn_norm_rpow_modulus_add_of_isUnit`
* `Papers.arxiv_2011_08443.exists_not_isMinOn_norm_rpow_modulus_add_finThree`
* `Papers.arxiv_2011_08443.ex21Operator`, `Papers.arxiv_2011_08443.ex21Operator_def`,
  `ex21Operator_apply`, `ex21_half_norm_modulus_add`,
  `Papers.arxiv_2011_08443.ex21_half_sInf_norm_rpow_modulus_add`,
  `Papers.arxiv_2011_08443.ex21_strict_refinement`
* `Papers.arxiv_2011_08443.numericalRadius_le_quarter_add_sqrt_rpow_modulus`
* `Papers.arxiv_2011_08443.numericalRadius_le_half_add_norm_rpow_half_le_sq`

## Source correspondence

Compiled `main.tex` (`arXiv:2011.08443v1`):
* Theorem 2.1 (eq. (2.1), eq. (2.2)):
  `Papers.arxiv_2011_08443.numericalRadius_le_half_norm_rpow_modulus_add_sub`,
  `Papers.arxiv_2011_08443.numericalRadius_le_half_sInf_norm_rpow_modulus_add`,
  `Papers.arxiv_2011_08443.isMinOn_norm_rpow_modulus_add_of_isStarNormal`,
  `Papers.arxiv_2011_08443.exists_isMinOn_norm_rpow_modulus_add_of_isUnit`,
  `Papers.arxiv_2011_08443.exists_not_isMinOn_norm_rpow_modulus_add_finThree`.
* Example 2.1: `Papers.arxiv_2011_08443.ex21Operator`,
  `Papers.arxiv_2011_08443.ex21Operator_def`, `Papers.arxiv_2011_08443.ex21Operator_apply`,
  `Papers.arxiv_2011_08443.ex21_half_norm_modulus_add`,
  `Papers.arxiv_2011_08443.ex21_half_sInf_norm_rpow_modulus_add`,
  `Papers.arxiv_2011_08443.ex21_strict_refinement`.
* Corollary 2.1: `Papers.arxiv_2011_08443.numericalRadius_le_quarter_add_sqrt_rpow_modulus`.
* Remark 2.1: `Papers.arxiv_2011_08443.numericalRadius_le_half_add_norm_rpow_half_le_sq`.

## Formalization notes

Theorem 2.1 (eq. (2.1)) writes `\min_{0 ≤ v ≤ 1}` rather than `\inf_{0 ≤ v ≤ 1}`: under the
paper's standard functional calculus convention `|T|^0 = I` (used for continuity at `0` in
Lemma 1.2 and for `‖|A^*|^{2v}‖ = ‖A‖^{2v}` at `v = 0, 1` in Corollary 2.1), the operator
`[[0, 1, 0], [0, 0, 1/2], [0, 0, 0]]` on `EuclideanSpace ℂ (Fin 3)` has infimum `5 / 4` over
`v ∈ [0, 1]` that is strictly smaller than every value on `[0, 1]` (`2` at the endpoints and
`1 + 4^{-v} > 5 / 4` on `(0, 1)`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProduct InnerProductSpace NNReal CStarAlgebra

namespace Papers.arxiv_2011_08443

section Theorem21

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Re-parameterized El-Haddad–Kittaneh numerical radius bound: for every `v ∈ [0, 1]`,
`A.numericalRadius ≤ (1 / 2) * ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖`. -/
theorem numericalRadius_le_half_norm_rpow_modulus_add_sub (A : H →L[ℂ] H) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    A.numericalRadius ≤ (1 / 2 : ℝ) * ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖ := by
  have h1v : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  have h := A.numericalRadius_le_half_norm_rpow_modulus_add h1v
  rwa [show 1 - (1 - v) = v by ring] at h

/-- **Infimum-form El-Haddad–Kittaneh numerical radius bound**: for any `A : H →L[ℂ] H`,
`A.numericalRadius ≤ (1 / 2) * sInf ((fun v ↦ ‖|A|^{2(1-v)} + |A^*|^{2v}‖) '' [0, 1])`. -/
theorem numericalRadius_le_half_sInf_norm_rpow_modulus_add (A : H →L[ℂ] H) :
    A.numericalRadius ≤
      (1 / 2 : ℝ) *
        sInf ((fun v : ℝ ↦ ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖) ''
          Set.Icc 0 1) := by
  set S : Set ℝ :=
    (fun v : ℝ ↦ ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖) '' Set.Icc 0 1
  have hne : S.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hlb : 2 * A.numericalRadius ≤ sInf S := by
    refine le_csInf hne ?_
    rintro y ⟨v, hv, rfl⟩
    linarith [numericalRadius_le_half_norm_rpow_modulus_add_sub A hv]
  linarith

/-- For any normal operator `A : H →L[ℂ] H`, the function
`v ↦ ‖|A|^{2(1-v)} + |A^*|^{2v}‖` attains its minimum on `[0, 1]` at `v = 1 / 2`, with value
`2 * ‖A‖`. -/
theorem isMinOn_norm_rpow_modulus_add_of_isStarNormal (A : H →L[ℂ] H) [IsStarNormal A] :
    IsMinOn (fun v : ℝ ↦ ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖)
        (Set.Icc 0 1) (1 / 2) ∧
      ‖A.modulus ^ (2 * (1 - (1 / 2 : ℝ))) + (A†).modulus ^ (2 * (1 / 2 : ℝ))‖ = 2 * ‖A‖ := by
  have hmod : (A†).modulus = A.modulus := IsStarNormal.modulus_adjoint_eq A
  have hval : ‖A.modulus ^ (2 * (1 - (1 / 2 : ℝ))) + (A†).modulus ^ (2 * (1 / 2 : ℝ))‖ =
      2 * ‖A‖ := by
    norm_num [hmod, CFC.rpow_one A.modulus A.modulus_nonneg, ← two_smul ℝ A.modulus,
      norm_smul, norm_modulus]
  refine ⟨fun v hv ↦ ?_, hval⟩
  change ‖A.modulus ^ (2 * (1 - (1 / 2 : ℝ))) + (A†).modulus ^ (2 * (1 / 2 : ℝ))‖ ≤
    ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖
  rw [hval]
  by_cases hH : Nontrivial H
  · have hmem : ‖A‖ ∈ spectrum ℝ A.modulus := by
      simpa [norm_modulus] using CStarAlgebra.norm_mem_spectrum_of_nonneg A.modulus A.modulus_nonneg
    have hsa : IsSelfAdjoint A.modulus := A.isSelfAdjoint_modulus
    have hnn : 0 ≤ A.modulus := A.modulus_nonneg
    rw [hmod]
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · have hid : A.modulus ^ (2 * (1 - (0 : ℝ))) + A.modulus ^ (2 * (0 : ℝ)) =
          cfc (fun t : ℝ ↦ t ^ 2 + 1) A.modulus := by
        rw [show (2 : ℝ) * (1 - (0 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
          show (2 : ℝ) * (0 : ℝ) = 0 by norm_num,
          CFC.rpow_natCast A.modulus 2 hnn, CFC.rpow_zero A.modulus hnn,
          ← cfc_pow_id (R := ℝ) A.modulus 2 hsa, ← cfc_const_one ℝ A.modulus,
          ← cfc_add A.modulus _ _ (by fun_prop) (by fun_prop)]
      rw [hid]
      have hspec := norm_apply_le_norm_cfc (fun t : ℝ ↦ t ^ 2 + 1) A.modulus hmem (by fun_prop)
      rw [Real.norm_of_nonneg (by positivity)] at hspec
      nlinarith [sq_nonneg (‖A‖ - 1)]
    · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
      · have hid : A.modulus ^ (2 * (1 - (1 : ℝ))) + A.modulus ^ (2 * (1 : ℝ)) =
            cfc (fun t : ℝ ↦ 1 + t ^ 2) A.modulus := by
          rw [show (2 : ℝ) * (1 - (1 : ℝ)) = 0 by norm_num,
            show (2 : ℝ) * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            CFC.rpow_zero A.modulus hnn, CFC.rpow_natCast A.modulus 2 hnn,
            ← cfc_const_one ℝ A.modulus, ← cfc_pow_id (R := ℝ) A.modulus 2 hsa,
            ← cfc_add A.modulus _ _ (by fun_prop) (by fun_prop)]
        rw [hid]
        have hspec := norm_apply_le_norm_cfc (fun t : ℝ ↦ 1 + t ^ 2) A.modulus hmem (by fun_prop)
        rw [Real.norm_of_nonneg (by positivity)] at hspec
        nlinarith [sq_nonneg (‖A‖ - 1)]
      · have hp1 : 0 < 2 * (1 - v) := by linarith
        have hp2 : 0 < 2 * v := by linarith
        have hcont1 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * (1 - v))) (spectrum ℝ A.modulus) :=
          continuousOn_id.rpow_const fun r hr ↦ by
            rcases eq_or_lt_of_le (spectrum_nonneg_of_nonneg hnn hr) with rfl | hpos
            · exact Or.inr hp1.le
            · exact Or.inl hpos.ne'
        have hcont2 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * v)) (spectrum ℝ A.modulus) :=
          continuousOn_id.rpow_const fun r hr ↦ by
            rcases eq_or_lt_of_le (spectrum_nonneg_of_nonneg hnn hr) with rfl | hpos
            · exact Or.inr hp2.le
            · exact Or.inl hpos.ne'
        have hid : A.modulus ^ (2 * (1 - v)) + A.modulus ^ (2 * v) =
            cfc (fun t : ℝ ↦ t ^ (2 * (1 - v)) + t ^ (2 * v)) A.modulus := by
          rw [CFC.rpow_eq_cfc_real hnn, CFC.rpow_eq_cfc_real hnn,
            ← cfc_add A.modulus _ _ hcont1 hcont2]
        rw [hid]
        have hspec := norm_apply_le_norm_cfc (fun t : ℝ ↦ t ^ (2 * (1 - v)) + t ^ (2 * v))
          A.modulus hmem (hcont1.add hcont2)
        have hnn_val : 0 ≤ ‖A‖ ^ (2 * (1 - v)) + ‖A‖ ^ (2 * v) := by positivity
        rw [Real.norm_of_nonneg hnn_val] at hspec
        have ham : 2 * ‖A‖ ≤ ‖A‖ ^ (2 * (1 - v)) + ‖A‖ ^ (2 * v) := by
          rcases eq_or_lt_of_le (norm_nonneg A) with h0 | hpos
          · simp [← h0, hp1.ne', hp2.ne']
          · have hprod : ‖A‖ ^ (2 * (1 - v)) * ‖A‖ ^ (2 * v) = ‖A‖ ^ 2 := by
              rw [← Real.rpow_add hpos, show 2 * (1 - v) + 2 * v = (2 : ℕ) by ring,
                Real.rpow_natCast]
            have hsq : 2 * ‖A‖ =
                2 * √(‖A‖ ^ (2 * (1 - v)) * ‖A‖ ^ (2 * v)) := by
              rw [hprod, Real.sqrt_sq (norm_nonneg A)]
            rw [hsq, Real.sqrt_mul (by positivity)]
            have hsq1 : √(‖A‖ ^ (2 * (1 - v))) ^ 2 = ‖A‖ ^ (2 * (1 - v)) :=
              Real.sq_sqrt (by positivity)
            have hsq2 : √(‖A‖ ^ (2 * v)) ^ 2 = ‖A‖ ^ (2 * v) := Real.sq_sqrt (by positivity)
            nlinarith [sq_nonneg (√(‖A‖ ^ (2 * (1 - v))) - √(‖A‖ ^ (2 * v)))]
        exact ham.trans hspec
  · rw [not_nontrivial_iff_subsingleton] at hH
    simp [Subsingleton.elim A 0]

private lemma continuous_rpow_of_nonneg_of_isUnit {T : H →L[ℂ] H} (hT_nn : 0 ≤ T)
    (hT_unit : IsUnit T) : Continuous (fun s : ℝ ↦ T ^ s) := by
  have hT_pos : ∀ x ∈ spectrum ℝ T, 0 < x := by
    intro x hx
    rcases eq_or_lt_of_le (spectrum_nonneg_of_nonneg hT_nn hx) with rfl | hpos
    · exfalso
      rw [spectrum.mem_iff, map_zero, zero_sub] at hx
      refine hx ⟨⟨-T, -(↑hT_unit.unit⁻¹ : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
      · calc (-T) * (-(↑hT_unit.unit⁻¹ : H →L[ℂ] H))
            = (hT_unit.unit : H →L[ℂ] H) * ↑hT_unit.unit⁻¹ := by
                rw [neg_mul_neg, hT_unit.unit_spec]
          _ = ↑(hT_unit.unit * hT_unit.unit⁻¹) := (Units.val_mul _ _).symm
          _ = 1 := by rw [mul_inv_cancel, Units.val_one]
      · calc (-(↑hT_unit.unit⁻¹ : H →L[ℂ] H)) * (-T)
            = (↑hT_unit.unit⁻¹ : H →L[ℂ] H) * hT_unit.unit := by
                rw [neg_mul_neg, hT_unit.unit_spec]
          _ = ↑(hT_unit.unit⁻¹ * hT_unit.unit) := (Units.val_mul _ _).symm
          _ = 1 := by rw [inv_mul_cancel, Units.val_one]
    · exact hpos
  rw [continuous_iff_continuousAt]
  intro s₀
  have hcomp : IsCompact (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ spectrum ℝ T) :=
    isCompact_Icc.prod (spectrum.isCompact T)
  have hcont_fn : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ p.1)
      (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ spectrum ℝ T) :=
    ContinuousOn.rpow continuousOn_snd continuousOn_fst fun p hp ↦
      Or.inl (hT_pos p.2 hp.2).ne'
  have hunif_fn := hcomp.uniformContinuousOn_of_continuous hcont_fn
  have h_unif : TendstoUniformlyOn (fun s x : ℝ ↦ x ^ s) (fun x : ℝ ↦ x ^ s₀)
      (𝓝 s₀) (spectrum ℝ T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp hunif_fn ε hε
    have hball : Set.Ioo (s₀ - min 1 δ) (s₀ + min 1 δ) ∈ 𝓝 s₀ :=
      Ioo_mem_nhds (by linarith [lt_min zero_lt_one hδ]) (by linarith [lt_min zero_lt_one hδ])
    filter_upwards [hball] with s hs x hx
    have hs_mem : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
      ⟨by linarith [hs.1, min_le_left 1 δ], by linarith [hs.2, min_le_left 1 δ]⟩
    have hs0_mem : s₀ ∈ Set.Icc (s₀ - 1) (s₀ + 1) := ⟨by linarith, by linarith⟩
    have hdist : dist (s₀, x) (s, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le (by rw [Real.dist_eq, abs_sub_comm, abs_lt]; exact
        ⟨by linarith [hs.1], by linarith [hs.2]⟩) (min_le_right 1 δ)
    exact hδ_prop (s₀, x) ⟨hs0_mem, hx⟩ (s, x) ⟨hs_mem, hx⟩ hdist
  have hF : ∀ᶠ s in 𝓝 s₀, ContinuousOn (fun x : ℝ ↦ x ^ s) (spectrum ℝ T) :=
    Eventually.of_forall fun s ↦ continuousOn_id.rpow_const fun x hx ↦
      Or.inl (hT_pos x hx).ne'
  have htend := tendsto_cfc_fun (a := T) h_unif hF
  change Tendsto (fun s : ℝ ↦ T ^ s) (𝓝 s₀) (𝓝 (T ^ s₀))
  simpa only [CFC.rpow_eq_cfc_real hT_nn] using htend

private lemma isUnit_star_clm {A : H →L[ℂ] H} (hA : IsUnit A) : IsUnit (star A) := by
  refine ⟨⟨star A, star (↑hA.unit⁻¹ : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
  · calc star A * star (↑hA.unit⁻¹ : H →L[ℂ] H)
        = star ((↑hA.unit⁻¹ : H →L[ℂ] H) * A) := (star_mul _ _).symm
      _ = star ((↑hA.unit⁻¹ : H →L[ℂ] H) * hA.unit) := by rw [hA.unit_spec]
      _ = star (↑(hA.unit⁻¹ * hA.unit) : H →L[ℂ] H) := by rw [Units.val_mul]
      _ = 1 := by rw [inv_mul_cancel, Units.val_one, star_one]
  · calc star (↑hA.unit⁻¹ : H →L[ℂ] H) * star A
        = star (A * (↑hA.unit⁻¹ : H →L[ℂ] H)) := (star_mul _ _).symm
      _ = star ((hA.unit : H →L[ℂ] H) * ↑hA.unit⁻¹) := by rw [hA.unit_spec]
      _ = star (↑(hA.unit * hA.unit⁻¹) : H →L[ℂ] H) := by rw [Units.val_mul]
      _ = 1 := by rw [mul_inv_cancel, Units.val_one, star_one]

private lemma isUnit_modulus_of_isUnit {A : H →L[ℂ] H} (hA : IsUnit A) : IsUnit A.modulus := by
  have hsq_unit : IsUnit (A.modulus * A.modulus) := by
    have hsq : A.modulus * A.modulus = star A * A := by
      rw [star_eq_adjoint, mul_def, mul_def, modulus_comp_modulus]
    rw [hsq]
    exact (isUnit_star_clm hA).mul hA
  have hcomm : Commute (hsq_unit.unit : H →L[ℂ] H) A.modulus := by
    change (hsq_unit.unit : H →L[ℂ] H) * A.modulus = A.modulus * (hsq_unit.unit : H →L[ℂ] H)
    rw [hsq_unit.unit_spec, mul_assoc]
  have hcomm_inv : Commute (↑hsq_unit.unit⁻¹ : H →L[ℂ] H) A.modulus := hcomm.units_inv_left
  refine ⟨⟨A.modulus, A.modulus * (↑hsq_unit.unit⁻¹ : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
  · calc A.modulus * (A.modulus * (↑hsq_unit.unit⁻¹ : H →L[ℂ] H))
        = (A.modulus * A.modulus) * ↑hsq_unit.unit⁻¹ := (mul_assoc _ _ _).symm
      _ = (hsq_unit.unit : H →L[ℂ] H) * ↑hsq_unit.unit⁻¹ := by rw [hsq_unit.unit_spec]
      _ = ↑(hsq_unit.unit * hsq_unit.unit⁻¹) := (Units.val_mul _ _).symm
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
  · calc (A.modulus * (↑hsq_unit.unit⁻¹ : H →L[ℂ] H)) * A.modulus
        = A.modulus * ((↑hsq_unit.unit⁻¹ : H →L[ℂ] H) * A.modulus) := mul_assoc _ _ _
      _ = A.modulus * (A.modulus * (↑hsq_unit.unit⁻¹ : H →L[ℂ] H)) := by rw [hcomm_inv.eq]
      _ = (A.modulus * A.modulus) * ↑hsq_unit.unit⁻¹ := (mul_assoc _ _ _).symm
      _ = (hsq_unit.unit : H →L[ℂ] H) * ↑hsq_unit.unit⁻¹ := by rw [hsq_unit.unit_spec]
      _ = ↑(hsq_unit.unit * hsq_unit.unit⁻¹) := (Units.val_mul _ _).symm
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]

/-- For every invertible bounded operator `A : H →L[ℂ] H`, the function
`v ↦ ‖|A|^{2(1-v)} + |A^*|^{2v}‖` attains its minimum on `[0, 1]`. -/
theorem exists_isMinOn_norm_rpow_modulus_add_of_isUnit {A : H →L[ℂ] H} (hA : IsUnit A) :
    ∃ v₀ ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun v : ℝ ↦ ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖)
        (Set.Icc 0 1) v₀ := by
  have hAadj : IsUnit (A†) := by
    rw [← star_eq_adjoint]
    exact isUnit_star_clm hA
  have hc1 : Continuous fun v : ℝ ↦ A.modulus ^ (2 * (1 - v)) :=
    (continuous_rpow_of_nonneg_of_isUnit A.modulus_nonneg (isUnit_modulus_of_isUnit hA)).comp
      (by fun_prop)
  have hc2 : Continuous fun v : ℝ ↦ (A†).modulus ^ (2 * v) :=
    (continuous_rpow_of_nonneg_of_isUnit (A†).modulus_nonneg
      (isUnit_modulus_of_isUnit hAadj)).comp (by fun_prop)
  exact isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    ((hc1.add hc2).norm.continuousOn)

end Theorem21

section FinThreeModel

private noncomputable def e3 (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i 1

private lemma e3_orthonormal : Orthonormal ℂ e3 :=
  EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)

private lemma e3_inner_self (i : Fin 3) : ⟪e3 i, e3 i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, e3_orthonormal.1 i]; norm_num

private lemma e3_inner_ne {i j : Fin 3} (hij : i ≠ j) : ⟪e3 i, e3 j⟫_ℂ = 0 :=
  e3_orthonormal.2 hij

private lemma e3_inner_vec (i : Fin 3) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪e3 i, x⟫_ℂ = x.ofLp i := by
  rw [e3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp

private noncomputable def diagFinThree (d : Fin 3 → ℝ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (d 0 : ℂ) • InnerProductSpace.rankOne ℂ (e3 0) (e3 0) +
    (d 1 : ℂ) • InnerProductSpace.rankOne ℂ (e3 1) (e3 1) +
    (d 2 : ℂ) • InnerProductSpace.rankOne ℂ (e3 2) (e3 2)

private lemma diagFinThree_apply (d : Fin 3 → ℝ) (x : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (diagFinThree d x).ofLp i = (d i : ℂ) * x.ofLp i := by
  rw [diagFinThree]
  simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, e3_inner_vec]
  dsimp only [e3]
  fin_cases i <;> simp

private lemma diagFinThree_e3 (d : Fin 3 → ℝ) (i : Fin 3) :
    diagFinThree d (e3 i) = (d i : ℂ) • e3 i := by
  ext j
  rw [diagFinThree_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [e3]
  fin_cases i <;> fin_cases j <;> simp

private lemma diagFinThree_nonneg {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ diagFinThree d := by
  rw [nonneg_iff_isPositive]
  have hp : ∀ i : Fin 3,
      ((d i : ℂ) • InnerProductSpace.rankOne ℂ (e3 i) (e3 i)).IsPositive := fun i ↦
    (InnerProductSpace.isPositive_rankOne_self (e3 i)).smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr (hd i))
  exact ((hp 0).add (hp 1)).add (hp 2)

private lemma diagFinThree_add (d₁ d₂ : Fin 3 → ℝ) :
    diagFinThree d₁ + diagFinThree d₂ = diagFinThree (fun i ↦ d₁ i + d₂ i) := by
  ext x i
  simp [diagFinThree_apply, add_mul]

private lemma diagFinThree_comp (d₁ d₂ : Fin 3 → ℝ) :
    diagFinThree d₁ ∘L diagFinThree d₂ = diagFinThree (fun i ↦ d₁ i * d₂ i) := by
  ext x i
  simp [diagFinThree_apply, mul_assoc]

private lemma diagFinThree_rpow {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i) {t : ℝ} (ht : 0 ≤ t) :
    (diagFinThree d) ^ t = diagFinThree (fun i ↦ d i ^ t) := by
  have hnn : 0 ≤ diagFinThree d := diagFinThree_nonneg hd
  have hsa : IsSelfAdjoint (diagFinThree d) := hnn.isSelfAdjoint
  have hf_cont : ContinuousOn (fun r : ℝ ↦ r ^ t) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr ht
      · exact Or.inl hpos.ne'
  rw [CFC.rpow_eq_cfc_real hnn]
  have he_val : ∀ i : Fin 3,
      cfc (fun r : ℝ ↦ r ^ t) (diagFinThree d) (e3 i) = ((d i ^ t : ℝ) : ℂ) • e3 i := by
    intro i
    let V : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (e3 i)
    let A₁ : ℂ →L[ℂ] ℂ := algebraMap ℝ (ℂ →L[ℂ] ℂ) (d i)
    have hA₁_sa : IsSelfAdjoint A₁ := by
      change star (algebraMap ℝ (ℂ →L[ℂ] ℂ) (d i)) = algebraMap ℝ (ℂ →L[ℂ] ℂ) (d i)
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, star_trivial]
    have hV : V ∘L A₁ = diagFinThree d ∘L V := by
      refine ContinuousLinearMap.ext fun c ↦ ?_
      have hV1 : V c = c • e3 i := by simp [V]
      have hA1 : A₁ c = (d i : ℂ) * c := by
        simp [A₁, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
      rw [comp_apply, comp_apply, hV1, hA1, map_smul, diagFinThree_e3, smul_smul, mul_comm c _]
      simp [V]
    have hspec1 : spectrum ℝ A₁ ⊆ Set.Ici 0 := fun r hr ↦ by
      have hsub := CFC.spectrum_algebraMap_subset (A := ℂ →L[ℂ] ℂ) (R := ℝ) (d i)
      rw [Set.mem_singleton_iff.mp (hsub hr)]
      exact hd i
    have hspec2 : spectrum ℝ (diagFinThree d) ⊆ Set.Ici 0 := fun r hr ↦
      spectrum_nonneg_of_nonneg hnn hr
    have hinter := cfc_comp_eq_comp_cfc hA₁_sa hsa hV
      (hf_cont.mono (Set.union_subset hspec1 hspec2))
    have hres := congrArg (fun f : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦ f 1) hinter
    simp only [comp_apply, V, smulRight_apply, one_apply_eq_self, one_smul] at hres
    rw [← hres]
    have hcfc_one : cfc (fun r : ℝ ↦ r ^ t) A₁ = algebraMap ℝ (ℂ →L[ℂ] ℂ) (d i ^ t) := by
      rw [cfc_algebraMap (f := fun r : ℝ ↦ r ^ t) (d i)]
    rw [hcfc_one, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, Complex.real_smul,
      mul_one]
  ext x j
  have hx_decomp : x = x.ofLp 0 • e3 0 + x.ofLp 1 • e3 1 + x.ofLp 2 • e3 2 := by
    ext k; fin_cases k <;> simp [e3]
  conv_lhs => rw [hx_decomp]
  simp only [map_add, map_smul, he_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [diagFinThree_apply]
  fin_cases j <;> simp [e3] <;> ring

private lemma norm_diagFinThree_of_nonneg {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ‖diagFinThree d‖ = max (d 0) (max (d 1) (d 2)) := by
  set M : ℝ := max (d 0) (max (d 1) (d 2))
  have hM : 0 ≤ M := le_trans (hd 0) (le_max_left _ _)
  refine le_antisymm (opNorm_le_bound _ hM fun x ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diagFinThree_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hd i)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd i) ?_ 2) (sq_nonneg _)
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · have h_le : ∀ i : Fin 3, d i ≤ ‖diagFinThree d‖ := fun i ↦ by
      have h1 := (diagFinThree d).le_opNorm (e3 i)
      rw [diagFinThree_e3, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hd i),
        e3_orthonormal.1 i, mul_one, mul_one] at h1
      exact h1
    exact max_le (h_le 0) (max_le (h_le 1) (h_le 2))

private noncomputable def shiftFinThree (a b : ℝ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (a : ℂ) • InnerProductSpace.rankOne ℂ (e3 0) (e3 1) +
    (b : ℂ) • InnerProductSpace.rankOne ℂ (e3 1) (e3 2)

private lemma shiftFinThree_adjoint (a b : ℝ) :
    (shiftFinThree a b)† =
      (a : ℂ) • InnerProductSpace.rankOne ℂ (e3 1) (e3 0) +
        (b : ℂ) • InnerProductSpace.rankOne ℂ (e3 2) (e3 1) := by
  rw [shiftFinThree, map_add, map_smulₛₗ, map_smulₛₗ,
    InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne]
  simp only [Complex.conj_ofReal]

private lemma shiftFinThree_modulus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (shiftFinThree a b).modulus = diagFinThree ![0, a, b] := by
  refine (eq_modulus_iff.mpr ⟨nonneg_iff_isPositive.mp (diagFinThree_nonneg fun i ↦ ?_), ?_⟩).symm
  · fin_cases i <;> simp [ha, hb]
  · rw [diagFinThree_comp]
    ext x i
    rw [diagFinThree_apply, comp_apply, shiftFinThree_adjoint, shiftFinThree]
    simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, e3_inner_vec,
      map_add, map_smul]
    dsimp only [e3]
    fin_cases i <;> simp <;> ring

private lemma shiftFinThree_adjoint_modulus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((shiftFinThree a b)†).modulus = diagFinThree ![a, b, 0] := by
  refine (eq_modulus_iff.mpr ⟨nonneg_iff_isPositive.mp (diagFinThree_nonneg fun i ↦ ?_), ?_⟩).symm
  · fin_cases i <;> simp [ha, hb]
  · rw [diagFinThree_comp, adjoint_adjoint]
    ext x i
    rw [diagFinThree_apply, comp_apply, shiftFinThree_adjoint, shiftFinThree]
    simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, e3_inner_vec,
      map_add, map_smul]
    dsimp only [e3]
    fin_cases i <;> simp <;> ring

private lemma shiftFinThree_rpow_sum_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ‖(shiftFinThree a b).modulus ^ (2 * (1 - v)) +
        ((shiftFinThree a b)†).modulus ^ (2 * v)‖ =
      max (0 ^ (2 * (1 - v)) + a ^ (2 * v))
        (max (a ^ (2 * (1 - v)) + b ^ (2 * v)) (b ^ (2 * (1 - v)) + 0 ^ (2 * v))) := by
  have h1v : 0 ≤ 2 * (1 - v) := by linarith [hv.2]
  have h2v : 0 ≤ 2 * v := by linarith [hv.1]
  rw [shiftFinThree_modulus ha hb, shiftFinThree_adjoint_modulus ha hb,
    diagFinThree_rpow (fun i ↦ by fin_cases i <;> simp [ha, hb]) h1v,
    diagFinThree_rpow (fun i ↦ by fin_cases i <;> simp [ha, hb]) h2v,
    diagFinThree_add,
    norm_diagFinThree_of_nonneg (fun i ↦ by
      fin_cases i
      · exact add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg ha _)
      · exact add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
      · exact add_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg le_rfl _))]
  simp

end FinThreeModel

section NonAttainmentCounterexample

/-- **Non-attainment counterexample for the modulus-power sum infimum**: under standard unital
CFC (`|T|^0 = 1`), the matrix `[[0, 1, 0], [0, 0, 1/2], [0, 0, 0]]` on `EuclideanSpace ℂ (Fin 3)`
has `sInf ((fun v ↦ ‖|A|^{2(1-v)} + |A^*|^{2v}‖) '' [0, 1]) = 5 / 4`, yet every `v ∈ [0, 1]`
gives a strictly larger value (`2` at endpoints, `1 + 4^{-v} > 5 / 4` on `(0, 1)`), so no minimum on
`[0, 1]` exists. -/
theorem exists_not_isMinOn_norm_rpow_modulus_add_finThree :
    ∃ A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      sInf ((fun v : ℝ ↦ ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖) ''
          Set.Icc 0 1) = 5 / 4 ∧
        ¬ ∃ v₀ ∈ Set.Icc (0 : ℝ) 1,
          IsMinOn (fun v : ℝ ↦ ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖)
            (Set.Icc 0 1) v₀ := by
  let A := shiftFinThree 1 (1 / 2)
  let g : ℝ → ℝ := fun v ↦ ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖
  have hgt : ∀ v ∈ Set.Icc (0 : ℝ) 1, (5 / 4 : ℝ) < g v := by
    intro v hv
    have hg := shiftFinThree_rpow_sum_norm (a := 1) (b := 1 / 2) zero_le_one (by norm_num) hv
    dsimp only [g, A]
    rw [hg]
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · norm_num
    · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
      · norm_num
      · have hp1 : 2 * (1 - v) ≠ 0 := by linarith
        have hp2 : 2 * v ≠ 0 := by linarith
        rw [Real.zero_rpow hp1, Real.zero_rpow hp2, zero_add, add_zero, Real.one_rpow,
          Real.one_rpow]
        have hlt_pow : (1 / 4 : ℝ) < (1 / 2 : ℝ) ^ (2 * v) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
          exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
        have hlt_max : (5 / 4 : ℝ) < 1 + (1 / 2 : ℝ) ^ (2 * v) := by linarith
        exact hlt_max.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hsInf : sInf (g '' Set.Icc 0 1) = 5 / 4 := by
    refine le_antisymm ?_ (le_csInf ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_)
    · have htend : Tendsto (fun v : ℝ ↦ 1 + (1 / 2 : ℝ) ^ (2 * v)) (𝓝[<] (1 : ℝ))
          (𝓝 (5 / 4 : ℝ)) := by
        have hc : Continuous (fun v : ℝ ↦ 1 + (1 / 2 : ℝ) ^ (2 * v)) :=
          continuous_const.add (continuous_const.rpow (by fun_prop) (by norm_num))
        simpa only [show (1 : ℝ) + (1 / 2 : ℝ) ^ (2 * (1 : ℝ)) = 5 / 4 by norm_num] using
          (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
      have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
      have hge := csInf_le ⟨0, by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _⟩
        (Set.mem_image_of_mem g hv_mem)
      have hg := shiftFinThree_rpow_sum_norm (a := 1) (b := 1 / 2) zero_le_one (by norm_num) hv_mem
      have hp1 : 2 * (1 - v) ≠ 0 := by linarith [hv.2]
      have hp2 : 2 * v ≠ 0 := by linarith [hv.1]
      have hval : g v = 1 + (1 / 2 : ℝ) ^ (2 * v) := by
        dsimp only [g, A]
        rw [hg, Real.zero_rpow hp1, Real.zero_rpow hp2, zero_add, add_zero, Real.one_rpow,
          Real.one_rpow]
        have h1 : (1 / 2 : ℝ) ^ (2 * (1 - v)) ≤ 1 :=
          Real.rpow_le_one (by norm_num) (by norm_num) (by linarith [hv.2])
        have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * v) := by positivity
        rw [max_eq_left (by linarith : (1 / 2 : ℝ) ^ (2 * (1 - v)) ≤ 1 + (1 / 2) ^ (2 * v)),
          max_eq_right (by linarith)]
      linarith
    · rintro _ ⟨v, hv, rfl⟩
      exact (hgt v hv).le
  refine ⟨A, hsInf, ?_⟩
  rintro ⟨v₀, hv₀, hmin⟩
  have hle : g v₀ ≤ sInf (g '' Set.Icc 0 1) :=
    le_csInf ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun _ ⟨v, hv, hgv⟩ ↦ hgv ▸ hmin hv
  rw [hsInf] at hle
  exact not_lt_of_ge hle (hgt v₀ hv₀)

end NonAttainmentCounterexample

section Example21

/-- The `3 × 3` weighted nilpotent shift operator `[[0, 1, 0], [0, 0, 2], [0, 0, 0]]` on
`EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def ex21Operator :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
    (2 : ℂ) •
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)

/-- Definitional formula for `ex21Operator`. -/
lemma ex21Operator_def :
    ex21Operator =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        (2 : ℂ) •
          InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) :=
  rfl

/-- Evaluation of `ex21Operator` on a vector in `EuclideanSpace ℂ (Fin 3)`. -/
@[simp, grind =] lemma ex21Operator_apply (x : EuclideanSpace ℂ (Fin 3)) :
    ex21Operator x =
      x.ofLp 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        (2 * x.ofLp 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℂ) := by
  rw [ex21Operator_def, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply,
    show ⟪EuclideanSpace.single (1 : Fin 3) 1, x⟫_ℂ = x.ofLp 1 from e3_inner_vec 1 x,
    show ⟪EuclideanSpace.single (2 : Fin 3) 1, x⟫_ℂ = x.ofLp 2 from e3_inner_vec 2 x,
    smul_smul]

private lemma ex21Operator_eq_shiftFinThree : ex21Operator = shiftFinThree 1 2 := by
  simp [ex21Operator_def, shiftFinThree, e3]

/-- For the `3 × 3` weighted shift `ex21Operator`, Kittaneh's symmetric modulus-sum bound
gives `(1 / 2) * ‖|A| + |A^*|‖ = 3 / 2`. -/
theorem ex21_half_norm_modulus_add :
    (1 / 2 : ℝ) * ‖ex21Operator.modulus + (ex21Operator†).modulus‖ = 3 / 2 := by
  rw [ex21Operator_eq_shiftFinThree, shiftFinThree_modulus zero_le_one (by norm_num),
    shiftFinThree_adjoint_modulus zero_le_one (by norm_num), diagFinThree_add,
    norm_diagFinThree_of_nonneg (fun i ↦ by fin_cases i <;> norm_num)]
  norm_num

/-- For the `3 × 3` weighted shift `ex21Operator`, the infimum over `[0, 1]` of
`(1 / 2) * ‖|A|^{2(1-v)} + |A^*|^{2v}‖` equals `(1 + √17) / 4`. -/
theorem ex21_half_sInf_norm_rpow_modulus_add :
    (1 / 2 : ℝ) *
        sInf ((fun v : ℝ ↦
            ‖ex21Operator.modulus ^ (2 * (1 - v)) + (ex21Operator†).modulus ^ (2 * v)‖) ''
          Set.Icc 0 1) =
      (1 + √17) / 4 := by
  let g : ℝ → ℝ := fun v ↦
    ‖ex21Operator.modulus ^ (2 * (1 - v)) + (ex21Operator†).modulus ^ (2 * v)‖
  set α : ℝ := (-1 + √17) / 2
  set M : ℝ := (1 + √17) / 2
  have h17_gt9 : (3 : ℝ) < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h17_lt81 : √17 < 9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα_gt1 : 1 < α := by dsimp only [α]; linarith
  have hα_lt4 : α < 4 := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have h4_gt1 : (1 : ℝ) < 4 := by norm_num
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos h4_gt1
  set v₀ : ℝ := Real.log α / Real.log 4
  have hv₀_mem : v₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Real.log_nonneg hα_gt1.le) hlog4_pos.le, (div_le_one hlog4_pos).mpr ?_⟩
    exact Real.log_le_log hα_pos hα_lt4.le
  have h4_v₀ : (4 : ℝ) ^ v₀ = α := by
    have hlog_eq : Real.log ((4 : ℝ) ^ v₀) = Real.log α := by
      rw [Real.log_rpow (by norm_num), div_mul_cancel₀ _ hlog4_pos.ne']
    exact Real.log_injOn_pos (Real.rpow_pos_of_pos (by norm_num) v₀) hα_pos hlog_eq
  have hα_quad : 1 + α = M ∧ 4 / α = M := by
    refine ⟨by dsimp only [α, M]; ring, ?_⟩
    rw [div_eq_iff hα_pos.ne']
    dsimp only [α, M]
    have hsq17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h2_val : ∀ v : ℝ, (2 : ℝ) ^ (2 * v) = (4 : ℝ) ^ v := fun v ↦ by
    rw [Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hgv₀ : g v₀ = M := by
    have hv_oo : 0 < v₀ ∧ v₀ < 1 :=
      ⟨div_pos (Real.log_pos hα_gt1) hlog4_pos,
        (div_lt_one hlog4_pos).mpr (Real.log_lt_log hα_pos hα_lt4)⟩
    have hg := shiftFinThree_rpow_sum_norm (a := 1) (b := 2) zero_le_one (by norm_num) hv₀_mem
    dsimp only [g]
    rw [ex21Operator_eq_shiftFinThree, hg, Real.zero_rpow (by linarith [hv_oo.2]),
      Real.zero_rpow (by linarith [hv_oo.1]), zero_add, add_zero, Real.one_rpow,
      Real.one_rpow, h2_val v₀, h2_val (1 - v₀), Real.rpow_sub (by norm_num), Real.rpow_one,
      h4_v₀, hα_quad.1, hα_quad.2]
    have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith
    simp [max_eq_right hM_ge1]
  have hlb : ∀ v ∈ Set.Icc (0 : ℝ) 1, M ≤ g v := by
    intro v hv
    have hM_le5 : M ≤ 5 := by dsimp only [M]; linarith
    have hg := shiftFinThree_rpow_sum_norm (a := 1) (b := 2) zero_le_one (by norm_num) hv
    dsimp only [g]
    rw [ex21Operator_eq_shiftFinThree, hg]
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · norm_num; exact hM_le5
    · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
      · norm_num; exact hM_le5
      · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_add, add_zero,
          Real.one_rpow, Real.one_rpow, h2_val v, h2_val (1 - v), Real.rpow_sub (by norm_num),
          Real.rpow_one]
        set u : ℝ := (4 : ℝ) ^ v
        have hu_pos : 0 < u := by positivity
        rcases le_total α u with hle | hge
        · have h1 : M ≤ 1 + u := by linarith [hα_quad.1]
          exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
        · have h2 : M ≤ 4 / u := by
            rw [← hα_quad.2]
            exact div_le_div_of_nonneg_left (by norm_num) hu_pos hge
          exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsInf_eq : sInf (g '' Set.Icc 0 1) = M :=
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _⟩
        ⟨v₀, hv₀_mem, hgv₀⟩)
      (le_csInf ⟨_, v₀, hv₀_mem, rfl⟩ fun _ ⟨v, hv, hgv⟩ ↦ hgv ▸ hlb v hv)
  rw [show (fun v : ℝ ↦
      ‖ex21Operator.modulus ^ (2 * (1 - v)) + (ex21Operator†).modulus ^ (2 * v)‖) = g from rfl,
    hsInf_eq]
  dsimp only [M]
  ring

/-- The infimum value `(1 + √17) / 4` strictly improves Kittaneh's symmetric bound:
`1.28 < (1 + √17) / 4 < 1.29 < 3 / 2`. -/
theorem ex21_strict_refinement :
    (128 / 100 : ℝ) < (1 + √17) / 4 ∧
      (1 + √17) / 4 < (129 / 100 : ℝ) ∧
      (1 + √17) / 4 <
        (1 / 2 : ℝ) * ‖ex21Operator.modulus + (ex21Operator†).modulus‖ := by
  have h17_lo : (412 / 100 : ℝ) < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h17_hi : √17 < (413 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [ex21_half_norm_modulus_add]
  exact ⟨by linarith, by linarith, by linarith⟩

end Example21

section Corollary21AndRemark21

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Power-modulus block-sum numerical radius bound**: for `A : H →L[ℂ] H` and `v ∈ [0, 1]`,
`A.numericalRadius` is at most `(1 / 4) * (‖A‖^(2*(1-v)) + ‖A‖^(2*v) +`
`√((‖A‖^(2*(1-v)) - ‖A‖^(2*v))^2 + 4 * ‖|A|^{1-v} |A^*|^v‖^2))`.
-/
theorem numericalRadius_le_quarter_add_sqrt_rpow_modulus (A : H →L[ℂ] H) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    A.numericalRadius ≤
      (1 / 4 : ℝ) *
        (‖A‖ ^ (2 * (1 - v)) + ‖A‖ ^ (2 * v) +
          √((‖A‖ ^ (2 * (1 - v)) - ‖A‖ ^ (2 * v)) ^ 2 +
            4 * ‖(A.modulus ^ (1 - v)) ∘L ((A†).modulus ^ v)‖ ^ 2)) := by
  by_cases hH : Nontrivial H
  · have h1 : A.numericalRadius ≤
        (1 / 2 : ℝ) * ‖A.modulus ^ (2 * (1 - v)) + (A†).modulus ^ (2 * v)‖ :=
      numericalRadius_le_half_norm_rpow_modulus_add_sub A hv
    have h2 := norm_add_le_half_add_sqrt_of_nonneg
      (CFC.rpow_nonneg (a := A.modulus) (y := 2 * (1 - v)))
      (CFC.rpow_nonneg (a := (A†).modulus) (y := 2 * v))
    have hnorm_rpow : ∀ (T : H →L[ℂ] H) {r : ℝ}, 0 ≤ r → ‖T.modulus ^ r‖ = ‖T‖ ^ r := by
      intro T r hr
      rcases eq_or_lt_of_le hr with rfl | hpos
      · rw [CFC.rpow_zero T.modulus T.modulus_nonneg, Real.rpow_zero, norm_one]
      · rw [norm_rpow_of_pos T.modulus_nonneg hpos, T.norm_modulus]
    have hn1 : ‖A.modulus ^ (2 * (1 - v))‖ = ‖A‖ ^ (2 * (1 - v)) :=
      hnorm_rpow A (by linarith [hv.2])
    have hn2 : ‖(A†).modulus ^ (2 * v)‖ = ‖A‖ ^ (2 * v) := by
      rw [hnorm_rpow (A†) (by linarith [hv.1]), adjoint.norm_map]
    have hs1 : CFC.sqrt (A.modulus ^ (2 * (1 - v))) = A.modulus ^ (1 - v) := by
      refine CFC.sqrt_unique ?_ CFC.rpow_nonneg
      rw [mul_def, ← rpow_add_of_nonneg A.modulus_nonneg (sub_nonneg.mpr hv.2)
        (sub_nonneg.mpr hv.2), ← two_mul]
    have hs2 : CFC.sqrt ((A†).modulus ^ (2 * v)) = (A†).modulus ^ v := by
      refine CFC.sqrt_unique ?_ CFC.rpow_nonneg
      rw [mul_def, ← rpow_add_of_nonneg (A†).modulus_nonneg hv.1 hv.1, ← two_mul]
    rw [hn1, hn2, hs1, hs2] at h2
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hH
    rw [Subsingleton.elim A 0, numericalRadius_zero]
    positivity

/-- **Cordes midpoint numerical radius chain**: applying Cordes' inequality at `p = 1 / 2` yields
`A.numericalRadius ≤ (1 / 2) * (‖A‖ + ‖|A|^{1/2} |A^*|^{1/2}‖) ≤ (1 / 2) * (‖A‖ + √‖A^2‖)`. -/
theorem numericalRadius_le_half_add_norm_rpow_half_le_sq (A : H →L[ℂ] H) :
    A.numericalRadius ≤
        (1 / 2 : ℝ) * (‖A‖ + ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖) ∧
      (1 / 2 : ℝ) * (‖A‖ + ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L ((A†).modulus ^ (1 / 2 : ℝ))‖) ≤
        (1 / 2 : ℝ) * (‖A‖ + √‖A ^ 2‖) := by
  have h1 := numericalRadius_le_quarter_add_sqrt_rpow_modulus A (v := 1 / 2) (by norm_num)
  norm_num [Real.rpow_one] at h1
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have hcord :=
    norm_rpow_comp_rpow_le A.modulus_nonneg (A†).modulus_nonneg (p := 1 / 2) (by norm_num)
  rw [A.norm_modulus_comp_adjoint_modulus, ← Real.sqrt_eq_rpow] at hcord
  exact ⟨by linarith, by linarith⟩

end Corollary21AndRemark21

end Papers.arxiv_2011_08443
