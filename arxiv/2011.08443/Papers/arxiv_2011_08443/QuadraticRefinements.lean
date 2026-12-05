module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Farzaneh Pouladi Najafabadi and Hamid Reza Moradi, "Advanced Refinements of Numerical Radius
Inequalities", arXiv:2011.08443 (v1), https://arxiv.org/abs/2011.08443. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08443.Preliminaries

import PaperLib.Analysis.InnerProductSpace.NumericalRangeCompression

/-!
# Quadratic Numerical Radius Refinements and Operator Norm Bounds (Section 2, Part 2)

Formalization of Theorem 2.2, Remarks 2.2–2.5, Corollary 2.2, Proposition 2.1, and Theorem 2.3
from Najafabadi and Moradi, *Advanced Refinements of Numerical Radius Inequalities*
(`arXiv:2011.08443v1`):
1. General functional-calculus quadratic refinement (Theorem 2.2, eqs. (2.3)–(2.5)), generalized
   to arbitrary continuous `f, g` on `[0, ∞)` with `f t * g t = t` without requiring `0 ≤ f t` or
   `0 ≤ g t`.
2. Power specializations (Remark 2.2), normal-operator sharpness at constant `1 / 4` (Remark 2.3,
   eq. (2.7)), strict refinement of Kittaneh's eq. (1.3) (Corollary 2.2, eq. (2.8), eq. (2.9)),
   refinement of the Sababheh–Moradi-type bound eq. (2.10) (Remark 2.4), and the reverse of
   Berger's power inequality eq. (1.2) at `n = 2` (Remark 2.5).
3. Modulus-square triangle-inequality refinement (Proposition 2.1, eq. (2.11)) and Cartesian
   refinement of Kittaneh's lower bound eq. (1.6) (Theorem 2.3, eqs. (2.13)–(2.14)).

## Main declarations

* `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_cfc_pow_four_add`
* `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_rpow_modulus_add`
* `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add`
* `Papers.arxiv_2011_08443.numericalRadius_sq_eq_quarter_norm_modulus_sq_add_of_isStarNormal`
* `Papers.arxiv_2011_08443.norm_modulus_comp_adjoint_modulus_add_le`
* `Papers.arxiv_2011_08443.numericalRadius_le_half_sqrt_norm_modulus_sq_add`
* `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add_le_numericalRadius`
* `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add_add_numericalRadius_sq`
* `Papers.arxiv_2011_08443.norm_add_le_sqrt_norm_modulus_sq_add`
* `Papers.arxiv_2011_08443.quarter_norm_modulus_sq_add_le_half_sqrt_numericalRadius_pow_four`

## Source correspondence

Compiled `main.tex` (`arXiv:2011.08443v1`):
* Theorem 2.2 (eqs. (2.3)–(2.5)):
  `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_cfc_pow_four_add`.
* Remark 2.2: `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_rpow_modulus_add`,
  `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add`.
* Remark 2.3 (eq. (2.7)):
  `Papers.arxiv_2011_08443.numericalRadius_sq_eq_quarter_norm_modulus_sq_add_of_isStarNormal`.
* Corollary 2.2 (eq. (2.8), eq. (2.9)):
  `Papers.arxiv_2011_08443.norm_modulus_comp_adjoint_modulus_add_le`,
  `Papers.arxiv_2011_08443.numericalRadius_le_half_sqrt_norm_modulus_sq_add`.
* Remark 2.4 (eq. (2.10)):
  `Papers.arxiv_2011_08443.numericalRadius_sq_le_quarter_norm_modulus_sq_add_le_numericalRadius`.
* Remark 2.5:
  `numericalRadius_sq_le_quarter_norm_modulus_sq_add_add_numericalRadius_sq`.
* Proposition 2.1 (eq. (2.11), eq. (2.12)):
  `Papers.arxiv_2011_08443.norm_add_le_sqrt_norm_modulus_sq_add`.
* Theorem 2.3 (eqs. (2.13)–(2.14)):
  `Papers.arxiv_2011_08443.quarter_norm_modulus_sq_add_le_half_sqrt_numericalRadius_pow_four`.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexStarModule
open ContinuousLinearMap

namespace Papers.arxiv_2011_08443

section Theorem22AndCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Functional-calculus quadratic numerical radius refinement**: for any `A : H →L[ℂ] H` and
continuous `f, g : ℝ → ℝ` on `[0, ∞)` satisfying `f t * g t = t` for `t ≥ 0`,
`ω(A)^2 ≤ 1/4 * ‖f(|A|)^4 + g(|A^*|)^4‖ + 1/4 * ‖f(|A|)^2 g(|A^*|)^2 + g(|A^*|)^2 f(|A|)^2‖`
`≤ 1/2 * ‖f(|A|)^4 + g(|A^*|)^4‖`. -/
theorem numericalRadius_sq_le_quarter_norm_cfc_pow_four_add (A : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hfg : ∀ t ≥ 0, f t * g t = t) :
    A.numericalRadius ^ 2 ≤
        (1 / 4 : ℝ) * ‖cfc f A.modulus ^ 4 + cfc g (A†).modulus ^ 4‖ +
          (1 / 4 : ℝ) *
            ‖(cfc f A.modulus ^ 2) ∘L (cfc g (A†).modulus ^ 2) +
              (cfc g (A†).modulus ^ 2) ∘L (cfc f A.modulus ^ 2)‖ ∧
      (1 / 4 : ℝ) * ‖cfc f A.modulus ^ 4 + cfc g (A†).modulus ^ 4‖ +
          (1 / 4 : ℝ) *
            ‖(cfc f A.modulus ^ 2) ∘L (cfc g (A†).modulus ^ 2) +
              (cfc g (A†).modulus ^ 2) ∘L (cfc f A.modulus ^ 2)‖ ≤
        (1 / 2 : ℝ) * ‖cfc f A.modulus ^ 4 + cfc g (A†).modulus ^ 4‖ := by
  set F : H →L[ℂ] H := cfc f A.modulus
  set G : H →L[ℂ] H := cfc g (A†).modulus
  set S : H →L[ℂ] H := F ^ 2
  set T : H →L[ℂ] H := G ^ 2
  have hF_sa : IsSelfAdjoint F := cfc_predicate f A.modulus
  have hG_sa : IsSelfAdjoint G := cfc_predicate g (A†).modulus
  have hS_sa : IsSelfAdjoint S := hF_sa.pow 2
  have hT_sa : IsSelfAdjoint T := hG_sa.pow 2
  have hST_sa : IsSelfAdjoint (S + T) := hS_sa.add hT_sa
  have hS4 : S ^ 2 = F ^ 4 := by
    dsimp only [S]
    rw [← pow_mul]
  have hT4 : T ^ 2 = G ^ 4 := by
    dsimp only [T]
    rw [← pow_mul]
  have hST_sq : (S + T) ^ 2 = S ^ 2 + T ^ 2 + (S ∘L T + T ∘L S) := by
    rw [sq, add_mul, mul_add, mul_add]
    conv_lhs => rw [← sq, ← sq, mul_def, mul_def]
    abel
  set M : ℝ := (1 / 4 : ℝ) * ‖S ^ 2 + T ^ 2‖ + (1 / 4 : ℝ) * ‖S ∘L T + T ∘L S‖
  have hM_nn : 0 ≤ M := by positivity
  have hrad_le : A.numericalRadius ≤ √M := by
    rw [numericalRadius_le_iff (Real.sqrt_nonneg M)]
    intro x hx
    refine Real.le_sqrt_of_sq_le ?_
    have hkato := A.norm_inner_le_norm_cfc_modulus_mul hf hg hfg x x
    have hkato_sq : ‖⟪A x, x⟫_ℂ‖ ^ 2 ≤ ‖F x‖ ^ 2 * ‖G x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hkato 2
    have hFx_sq : ‖F x‖ ^ 2 = RCLike.re ⟪S x, x⟫_ℂ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hF_sa.isSymmetric.apply_clm (F x) x,
        ← comp_apply (f := F), ← mul_def, ← sq]
    have hGx_sq : ‖G x‖ ^ 2 = RCLike.re ⟪T x, x⟫_ℂ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hG_sa.isSymmetric.apply_clm (G x) x,
        ← comp_apply (f := G), ← mul_def, ← sq]
    have ham : RCLike.re ⟪S x, x⟫_ℂ * RCLike.re ⟪T x, x⟫_ℂ ≤
        (1 / 4 : ℝ) * (RCLike.re ⟪S x, x⟫_ℂ + RCLike.re ⟪T x, x⟫_ℂ) ^ 2 := by
      nlinarith [sq_nonneg (RCLike.re ⟪S x, x⟫_ℂ - RCLike.re ⟪T x, x⟫_ℂ)]
    have hre_add : RCLike.re ⟪S x, x⟫_ℂ + RCLike.re ⟪T x, x⟫_ℂ =
        RCLike.re ⟪(S + T) x, x⟫_ℂ := by
      rw [add_apply, inner_add_left, map_add]
    have hcs : (RCLike.re ⟪(S + T) x, x⟫_ℂ) ^ 2 ≤ RCLike.re ⟪((S + T) ^ 2) x, x⟫_ℂ := by
      have h1 : (RCLike.re ⟪(S + T) x, x⟫_ℂ) ^ 2 ≤ ‖⟪(S + T) x, x⟫_ℂ‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using RCLike.abs_re_le_norm ⟪(S + T) x, x⟫_ℂ)
      have h2 : ‖⟪(S + T) x, x⟫_ℂ‖ ^ 2 ≤ ‖(S + T) x‖ ^ 2 := by
        have hcs_in : ‖⟪(S + T) x, x⟫_ℂ‖ ≤ ‖(S + T) x‖ := by
          simpa [hx] using @norm_inner_le_norm ℂ H _ _ _ ((S + T) x) x
        exact pow_le_pow_left₀ (norm_nonneg _) hcs_in 2
      have h3 : ‖(S + T) x‖ ^ 2 = RCLike.re ⟪((S + T) ^ 2) x, x⟫_ℂ := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hST_sa.isSymmetric.apply_clm ((S + T) x) x,
          ← comp_apply (f := S + T), ← mul_def, ← sq]
      linarith
    have hquad_le : RCLike.re ⟪((S + T) ^ 2) x, x⟫_ℂ ≤
        ‖S ^ 2 + T ^ 2‖ + ‖S ∘L T + T ∘L S‖ := by
      have hre_le : RCLike.re ⟪((S + T) ^ 2) x, x⟫_ℂ ≤ ‖(S + T) ^ 2‖ := by
        refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
        simpa [hx] using mul_le_mul_of_nonneg_right (((S + T) ^ 2).le_opNorm x) (norm_nonneg x)
      rw [hST_sq] at hre_le ⊢
      exact hre_le.trans (norm_add_le _ _)
    rw [norm_inner_symm, hFx_sq, hGx_sq] at hkato_sq
    rw [hre_add] at ham
    dsimp only [M]
    linarith
  have h1 : A.numericalRadius ^ 2 ≤ M := by
    have hsq := pow_le_pow_left₀ A.numericalRadius_nonneg hrad_le 2
    rwa [Real.sq_sqrt hM_nn] at hsq
  have h18 : ‖S ∘L T + T ∘L S‖ ≤ ‖S ^ 2 + T ^ 2‖ := by
    have hp1 : 0 ≤ (S + T) ^ 2 := by
      rw [sq]
      nth_rw 1 [← hST_sa.star_eq]
      exact star_mul_self_nonneg (S + T)
    have hp2 : 0 ≤ (S - T) ^ 2 := by
      have hST_sub_sa : IsSelfAdjoint (S - T) := hS_sa.sub hT_sa
      rw [sq]
      nth_rw 1 [← hST_sub_sa.star_eq]
      exact star_mul_self_nonneg (S - T)
    have hdiff : (S + T) ^ 2 - (S - T) ^ 2 = (2 : ℝ) • (S ∘L T + T ∘L S) := by
      rw [two_smul, sq, sq, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, mul_def, mul_def]
      abel
    have hsum : (S + T) ^ 2 + (S - T) ^ 2 = (2 : ℝ) • (S ^ 2 + T ^ 2) := by
      rw [two_smul, sq, sq, sq, sq, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
      abel
    have hnorm := norm_sub_le_norm_add_of_nonneg hp1 hp2
    rw [hdiff, hsum, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)] at hnorm
    linarith
  have h2 : M ≤ (1 / 2 : ℝ) * ‖S ^ 2 + T ^ 2‖ := by
    dsimp only [M]
    linarith
  dsimp only [M] at h1 h2
  rw [hS4, hT4] at h1 h2
  exact ⟨h1, h2⟩

private lemma rpow_pow_nat_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) : (T ^ r) ^ n = T ^ ((n : ℝ) * r) := by
  induction n with
  | zero => simp [CFC.rpow_zero T hT]
  | succ n ih =>
    rw [pow_succ, ih, mul_def, ← rpow_add_of_nonneg hT (mul_nonneg (Nat.cast_nonneg n) hr) hr,
      Nat.cast_succ, add_mul, one_mul]

/-- **Power-modulus quadratic numerical radius refinement** (`v ∈ [0, 1]`):
`ω(A)^2 ≤ 1/4 * ‖|A|^{4(1-v)} + |A^*|^{4v}‖`
`  + 1/4 * ‖|A|^{2(1-v)} |A^*|^{2v} + |A^*|^{2v} |A|^{2(1-v)}‖`
`≤ 1/2 * ‖|A|^{4(1-v)} + |A^*|^{4v}‖`. -/
theorem numericalRadius_sq_le_quarter_norm_rpow_modulus_add (A : H →L[ℂ] H) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    A.numericalRadius ^ 2 ≤
        (1 / 4 : ℝ) * ‖A.modulus ^ (4 * (1 - v)) + (A†).modulus ^ (4 * v)‖ +
          (1 / 4 : ℝ) *
            ‖(A.modulus ^ (2 * (1 - v))) ∘L ((A†).modulus ^ (2 * v)) +
              ((A†).modulus ^ (2 * v)) ∘L (A.modulus ^ (2 * (1 - v)))‖ ∧
      (1 / 4 : ℝ) * ‖A.modulus ^ (4 * (1 - v)) + (A†).modulus ^ (4 * v)‖ +
          (1 / 4 : ℝ) *
            ‖(A.modulus ^ (2 * (1 - v))) ∘L ((A†).modulus ^ (2 * v)) +
              ((A†).modulus ^ (2 * v)) ∘L (A.modulus ^ (2 * (1 - v)))‖ ≤
        (1 / 2 : ℝ) * ‖A.modulus ^ (4 * (1 - v)) + (A†).modulus ^ (4 * v)‖ := by
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hf : ContinuousOn (fun t : ℝ ↦ t ^ (1 - v)) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr h1v
      · exact Or.inl hpos.ne'
  have hg : ContinuousOn (fun t : ℝ ↦ t ^ v) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun r hr ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
      · exact Or.inr hv.1
      · exact Or.inl hpos.ne'
  have hfg : ∀ t ≥ 0, (fun r : ℝ ↦ r ^ (1 - v)) t * (fun r : ℝ ↦ r ^ v) t = t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · by_cases hv0 : v = 0
      · simp [hv0]
      · simp [Real.zero_rpow hv0]
    · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have h := numericalRadius_sq_le_quarter_norm_cfc_pow_four_add A hf hg hfg
  rw [← CFC.rpow_eq_cfc_real A.modulus_nonneg, ← CFC.rpow_eq_cfc_real (A†).modulus_nonneg,
    rpow_pow_nat_of_nonneg A.modulus_nonneg h1v 4,
    rpow_pow_nat_of_nonneg (A†).modulus_nonneg hv.1 4,
    rpow_pow_nat_of_nonneg A.modulus_nonneg h1v 2,
    rpow_pow_nat_of_nonneg (A†).modulus_nonneg hv.1 2] at h
  simpa only [Nat.cast_ofNat] using h

/-- **Symmetric modulus-square refinement** (`v = 1 / 2`):
`ω(A)^2 ≤ 1/4 * ‖|A|^2 + |A^*|^2‖ + 1/4 * ‖|A| |A^*| + |A^*| |A|‖ ≤ 1/2 * ‖|A|^2 + |A^*|^2‖`. -/
theorem numericalRadius_sq_le_quarter_norm_modulus_sq_add (A : H →L[ℂ] H) :
    A.numericalRadius ^ 2 ≤
        (1 / 4 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
          (1 / 4 : ℝ) *
            ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖ ∧
      (1 / 4 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
          (1 / 4 : ℝ) *
            ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖ ≤
        (1 / 2 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ := by
  have h := numericalRadius_sq_le_quarter_norm_rpow_modulus_add A (v := 1 / 2) (by norm_num)
  rw [show (4 : ℝ) * (1 - (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
    show (4 : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 by norm_num,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    CFC.rpow_natCast A.modulus 2 A.modulus_nonneg,
    CFC.rpow_natCast (A†).modulus 2 (A†).modulus_nonneg,
    CFC.rpow_one A.modulus A.modulus_nonneg,
    CFC.rpow_one (A†).modulus (A†).modulus_nonneg] at h
  exact h

/-- For a normal operator `A : H →L[ℂ] H`, both `ω(A) ^ 2` and
`(1 / 4) * (‖|A|^2 + |A^*|^2‖ + ‖|A||A^*| + |A^*||A|‖)` equal `‖A‖ ^ 2`, showing the constant
`1 / 4` is sharp in general. -/
theorem numericalRadius_sq_eq_quarter_norm_modulus_sq_add_of_isStarNormal (A : H →L[ℂ] H)
    [IsStarNormal A] :
    A.numericalRadius ^ 2 = ‖A‖ ^ 2 ∧
      (1 / 4 : ℝ) *
          (‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
            ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖) =
        ‖A‖ ^ 2 := by
  have hmod : (A†).modulus = A.modulus := IsStarNormal.modulus_adjoint_eq A
  have hsq : A.modulus ^ 2 = A† ∘L A := by
    rw [sq, mul_def, modulus_comp_modulus]
  have hnorm_sq : ‖A.modulus ^ 2‖ = ‖A‖ ^ 2 := by
    rw [hsq, ← mul_def, ← star_eq_adjoint, CStarRing.norm_star_mul_self, sq]
  refine ⟨by rw [numericalRadius_eq_opNorm_of_isStarNormal A], ?_⟩
  rw [hmod, ← mul_def, ← sq, ← two_smul ℝ (A.modulus ^ 2), norm_smul,
    Real.norm_of_nonneg (by norm_num), hnorm_sq]
  ring

/-- Anticommutator norm bound for the moduli of `A` and `A†`:
`‖|A| |A^*| + |A^*| |A|‖ ≤ 2 * ‖A ^ 2‖`. -/
theorem norm_modulus_comp_adjoint_modulus_add_le (A : H →L[ℂ] H) :
    ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖ ≤ 2 * ‖A ^ 2‖ := by
  have hadj : (A.modulus ∘L (A†).modulus)† = (A†).modulus ∘L A.modulus := by
    rw [adjoint_comp, A.isSelfAdjoint_modulus.adjoint_eq, (A†).isSelfAdjoint_modulus.adjoint_eq]
  calc ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖
      ≤ ‖A.modulus ∘L (A†).modulus‖ + ‖(A†).modulus ∘L A.modulus‖ := norm_add_le _ _
    _ = ‖A.modulus ∘L (A†).modulus‖ + ‖(A.modulus ∘L (A†).modulus)†‖ := by rw [hadj]
    _ = 2 * ‖A.modulus ∘L (A†).modulus‖ := by rw [adjoint.norm_map, two_mul]
    _ = 2 * ‖A ^ 2‖ := by rw [A.norm_modulus_comp_adjoint_modulus]

/-- **Square-root modulus-anticommutator numerical radius bound**:
`ω(A) ≤ 1/2 * √(‖|A|^2 + |A^*|^2‖ + ‖|A| |A^*| + |A^*| |A|‖) ≤ 1/2 * (‖A‖ + √‖A^2‖)`. -/
theorem numericalRadius_le_half_sqrt_norm_modulus_sq_add (A : H →L[ℂ] H) :
    A.numericalRadius ≤
        (1 / 2 : ℝ) *
          √(‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
            ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖) ∧
      (1 / 2 : ℝ) *
          √(‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
            ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖) ≤
        (1 / 2 : ℝ) * (‖A‖ + √‖A ^ 2‖) := by
  set S : ℝ :=
    ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ + ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖
  have h1_sq : A.numericalRadius ^ 2 ≤ (1 / 4 : ℝ) * S := by
    have h := (numericalRadius_sq_le_quarter_norm_modulus_sq_add A).1
    dsimp only [S]
    linarith
  have h1 : A.numericalRadius ≤ (1 / 2 : ℝ) * √S := by
    have h := Real.le_sqrt_of_sq_le h1_sq
    rwa [show (1 / 4 : ℝ) * S = ((1 / 2 : ℝ) ^ 2) * S by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)] at h
  have hkit := A.norm_modulus_sq_add_adjoint_modulus_sq_le
  have h15 := norm_modulus_comp_adjoint_modulus_add_le A
  have hA2_sq : ‖A ^ 2‖ ≤ ‖A‖ ^ 2 := by
    rw [sq, mul_def, sq]
    exact opNorm_comp_le A A
  have hA2_le : √‖A ^ 2‖ ≤ ‖A‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg A, hA2_sq⟩
  have hA2_mul : ‖A ^ 2‖ ≤ ‖A‖ * √‖A ^ 2‖ := by
    calc ‖A ^ 2‖ = √‖A ^ 2‖ * √‖A ^ 2‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ ‖A‖ * √‖A ^ 2‖ := mul_le_mul_of_nonneg_right hA2_le (Real.sqrt_nonneg _)
  have hS_le : S ≤ (‖A‖ + √‖A ^ 2‖) ^ 2 := by
    dsimp only [S]
    nlinarith [Real.sq_sqrt (norm_nonneg (A ^ 2))]
  have h2 : (1 / 2 : ℝ) * √S ≤ (1 / 2 : ℝ) * (‖A‖ + √‖A ^ 2‖) := by
    have hsqrt_le := Real.sqrt_le_sqrt hS_le
    rw [Real.sqrt_sq (by positivity)] at hsqrt_le
    linarith
  exact ⟨h1, h2⟩

/-- **Numerical-radius comparison**: the symmetric modulus-anticommutator bound refines
`ω(A)^2 ≤ 1/4 * ‖|A|^2 + |A^*|^2‖ + 1/2 * ω(|A| |A^*|)`. -/
theorem numericalRadius_sq_le_quarter_norm_modulus_sq_add_le_numericalRadius (A : H →L[ℂ] H) :
    A.numericalRadius ^ 2 ≤
        (1 / 4 : ℝ) *
          (‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
            ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖) ∧
      (1 / 4 : ℝ) *
          (‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
            ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖) ≤
        (1 / 4 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
          (1 / 2 : ℝ) * (A.modulus ∘L (A†).modulus).numericalRadius := by
  have h1 : A.numericalRadius ^ 2 ≤
      (1 / 4 : ℝ) *
        (‖A.modulus ^ 2 + (A†).modulus ^ 2‖ +
          ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖) := by
    linarith [(numericalRadius_sq_le_quarter_norm_modulus_sq_add A).1]
  have hadj : (A.modulus ∘L (A†).modulus)† = (A†).modulus ∘L A.modulus := by
    rw [adjoint_comp, A.isSelfAdjoint_modulus.adjoint_eq, (A†).isSelfAdjoint_modulus.adjoint_eq]
  have hsa : IsSelfAdjoint (A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus) := by
    rw [isSelfAdjoint_iff', map_add, adjoint_comp, adjoint_comp,
      A.isSelfAdjoint_modulus.adjoint_eq, (A†).isSelfAdjoint_modulus.adjoint_eq, add_comm]
  have hnorm_rad :
      ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖ ≤
        2 * (A.modulus ∘L (A†).modulus).numericalRadius := by
    rw [← hsa.numericalRadius_eq_opNorm]
    calc (A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus).numericalRadius
        ≤ (A.modulus ∘L (A†).modulus).numericalRadius +
            ((A†).modulus ∘L A.modulus).numericalRadius := numericalRadius_add_le _ _
      _ = (A.modulus ∘L (A†).modulus).numericalRadius +
            ((A.modulus ∘L (A†).modulus)†).numericalRadius := by rw [hadj]
      _ = 2 * (A.modulus ∘L (A†).modulus).numericalRadius := by
            rw [numericalRadius_adjoint, two_mul]
  exact ⟨h1, by linarith⟩

/-- **Quadratic reverse power bound**:
`1/4 * ‖|A| |A^*| + |A^*| |A|‖ ≤ 1/2 * ‖A ^ 2‖ ≤ ω(A ^ 2)` and
`ω(A) ^ 2 ≤ 1/4 * ‖|A|^2 + |A^*|^2‖ + ω(A ^ 2)`. -/
theorem numericalRadius_sq_le_quarter_norm_modulus_sq_add_add_numericalRadius_sq (A : H →L[ℂ] H) :
    (1 / 4 : ℝ) * ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖ ≤
        (1 / 2 : ℝ) * ‖A ^ 2‖ ∧
      (1 / 2 : ℝ) * ‖A ^ 2‖ ≤ (A ^ 2).numericalRadius ∧
      A.numericalRadius ^ 2 ≤
        (1 / 4 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ + (A ^ 2).numericalRadius := by
  have h15 : (1 / 4 : ℝ) * ‖A.modulus ∘L (A†).modulus + (A†).modulus ∘L A.modulus‖ ≤
      (1 / 2 : ℝ) * ‖A ^ 2‖ := by
    linarith [norm_modulus_comp_adjoint_modulus_add_le A]
  have h0 : (1 / 2 : ℝ) * ‖A ^ 2‖ ≤ (A ^ 2).numericalRadius := by
    linarith [(A ^ 2).half_opNorm_le_numericalRadius]
  have h25 := (numericalRadius_sq_le_quarter_norm_modulus_sq_add A).1
  exact ⟨h15, h0, by linarith⟩

end Theorem22AndCorollaries

section Proposition21AndTheorem23

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Refinement of the operator norm triangle inequality**:
`‖A + B‖ ≤ √(‖|A|^2 + |B|^2‖ + ‖A^* B + B^* A‖) ≤ √(‖A‖^2 + ‖B‖^2 + 2‖A^* B‖) ≤ ‖A‖ + ‖B‖`.
-/
theorem norm_add_le_sqrt_norm_modulus_sq_add (A B : H →L[ℂ] H) :
    ‖A + B‖ ≤ √(‖A.modulus ^ 2 + B.modulus ^ 2‖ + ‖(A†) ∘L B + (B†) ∘L A‖) ∧
      √(‖A.modulus ^ 2 + B.modulus ^ 2‖ + ‖(A†) ∘L B + (B†) ∘L A‖) ≤
        √(‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * ‖(A†) ∘L B‖) ∧
      √(‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * ‖(A†) ∘L B‖) ≤ ‖A‖ + ‖B‖ := by
  have hsq_id : ((A + B)†) ∘L (A + B) =
      (A.modulus ^ 2 + B.modulus ^ 2) + ((A†) ∘L B + (B†) ∘L A) := by
    rw [map_add, add_comp, comp_add, comp_add,
      show (A†) ∘L A = A.modulus ^ 2 by rw [sq, mul_def, modulus_comp_modulus],
      show (B†) ∘L B = B.modulus ^ 2 by rw [sq, mul_def, modulus_comp_modulus]]
    abel
  have hnorm_sq : ‖A + B‖ ^ 2 = ‖((A + B)†) ∘L (A + B)‖ := by
    rw [← mul_def, ← star_eq_adjoint, CStarRing.norm_star_mul_self, sq]
  have h1_sq : ‖A + B‖ ^ 2 ≤
      ‖A.modulus ^ 2 + B.modulus ^ 2‖ + ‖(A†) ∘L B + (B†) ∘L A‖ := by
    rw [hnorm_sq, hsq_id]
    exact norm_add_le _ _
  have h1 : ‖A + B‖ ≤ √(‖A.modulus ^ 2 + B.modulus ^ 2‖ + ‖(A†) ∘L B + (B†) ∘L A‖) :=
    Real.le_sqrt_of_sq_le h1_sq
  have hA_sq : ‖A.modulus ^ 2‖ = ‖A‖ ^ 2 := by
    rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint,
      CStarRing.norm_star_mul_self, sq]
  have hB_sq : ‖B.modulus ^ 2‖ = ‖B‖ ^ 2 := by
    rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint,
      CStarRing.norm_star_mul_self, sq]
  have hcross : ‖(A†) ∘L B + (B†) ∘L A‖ ≤ 2 * ‖(A†) ∘L B‖ := by
    have hadj : ((A†) ∘L B)† = (B†) ∘L A := by rw [adjoint_comp, adjoint_adjoint]
    calc ‖(A†) ∘L B + (B†) ∘L A‖
        ≤ ‖(A†) ∘L B‖ + ‖(B†) ∘L A‖ := norm_add_le _ _
      _ = ‖(A†) ∘L B‖ + ‖((A†) ∘L B)†‖ := by rw [hadj]
      _ = 2 * ‖(A†) ∘L B‖ := by rw [adjoint.norm_map, two_mul]
  have h2 : √(‖A.modulus ^ 2 + B.modulus ^ 2‖ + ‖(A†) ∘L B + (B†) ∘L A‖) ≤
      √(‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * ‖(A†) ∘L B‖) := by
    refine Real.sqrt_le_sqrt ?_
    have hsum := (norm_add_le (A.modulus ^ 2) (B.modulus ^ 2)).trans_eq (by rw [hA_sq, hB_sq])
    linarith
  have hsub : ‖(A†) ∘L B‖ ≤ ‖A‖ * ‖B‖ := by
    simpa [adjoint.norm_map] using opNorm_comp_le (A†) B
  have h3 : √(‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * ‖(A†) ∘L B‖) ≤ ‖A‖ + ‖B‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  exact ⟨h1, h2, h3⟩

/-- **Cartesian refinement of Kittaneh's modulus-square lower bound**:
`1/4 * ‖|A|^2 + |A^*|^2‖ ≤ 1/2 * √(2 * ω(A)^4 + 1/8 * ‖(A + A^*)^2 (A - A^*)^2‖) ≤ ω(A)^2`. -/
theorem quarter_norm_modulus_sq_add_le_half_sqrt_numericalRadius_pow_four (A : H →L[ℂ] H) :
    (1 / 4 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤
        (1 / 2 : ℝ) *
          √(2 * A.numericalRadius ^ 4 +
            (1 / 8 : ℝ) * ‖((A + A†) ^ 2) ∘L ((A - A†) ^ 2)‖) ∧
      (1 / 2 : ℝ) *
          √(2 * A.numericalRadius ^ 4 +
            (1 / 8 : ℝ) * ‖((A + A†) ^ 2) ∘L ((A - A†) ^ 2)‖) ≤
        A.numericalRadius ^ 2 := by
  set B : H →L[ℂ] H := (ℜ A : H →L[ℂ] H)
  set C : H →L[ℂ] H := (ℑ A : H →L[ℂ] H)
  have hB_sa : IsSelfAdjoint B := (ℜ A).2
  have hC_sa : IsSelfAdjoint C := (ℑ A).2
  have hcart : B + Complex.I • C = A := realPart_add_I_smul_imaginaryPart A
  have hcart_adj : B - Complex.I • C = A† := by
    calc B - Complex.I • C = star B + star (Complex.I • C) := by
          rw [hB_sa.star_eq, star_smul, hC_sa.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
            sub_eq_add_neg]
      _ = star (B + Complex.I • C) := (star_add _ _).symm
      _ = A† := by rw [hcart, star_eq_adjoint]
  have hadd_mod : A.modulus ^ 2 + (A†).modulus ^ 2 = (2 : ℝ) • (B ^ 2 + C ^ 2) := by
    have h1 : A.modulus ^ 2 = (B - Complex.I • C) * (B + Complex.I • C) := by
      rw [sq, mul_def, modulus_comp_modulus, hcart, hcart_adj, ← mul_def]
    have h2 : (A†).modulus ^ 2 = (B + Complex.I • C) * (B - Complex.I • C) := by
      rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, hcart, hcart_adj, ← mul_def]
    have hIC : (Complex.I • C) * (Complex.I • C) = -(C ^ 2) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, sq]
    rw [h1, h2, sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, hIC, ← sq,
      two_smul ℝ (B ^ 2 + C ^ 2)]
    simp only [sub_eq_add_neg, neg_neg]
    abel
  have hB_le : ‖B‖ ≤ A.numericalRadius := by
    rw [← hB_sa.numericalRadius_eq_opNorm, numericalRadius_le_iff A.numericalRadius_nonneg]
    intro x hx
    rw [inner_realPart_apply_self, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (by simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x)
  have hC_le : ‖C‖ ≤ A.numericalRadius := by
    rw [← hC_sa.numericalRadius_eq_opNorm, numericalRadius_le_iff A.numericalRadius_nonneg]
    intro x hx
    rw [inner_imaginaryPart_apply_self, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans
      (by simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x)
  have hprod_id :
      ((A + A†) ^ 2) ∘L ((A - A†) ^ 2) = (-16 : ℂ) • ((B ^ 2) ∘L (C ^ 2)) := by
    have hAp : A + A† = (2 : ℂ) • B := by
      rw [← hcart_adj, ← hcart, two_smul]; abel
    have hAm : A - A† = (2 * Complex.I) • C := by
      rw [← hcart_adj, ← hcart, mul_smul, two_smul]; abel
    rw [hAp, hAm, sq, sq, sq, sq, ← mul_def, ← mul_def]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hnorm_prod :
      2 * ‖(B ^ 2) ∘L (C ^ 2)‖ = (1 / 8 : ℝ) * ‖((A + A†) ^ 2) ∘L ((A - A†) ^ 2)‖ := by
    rw [hprod_id, norm_smul, show ‖(-16 : ℂ)‖ = 16 by norm_num]
    ring
  have hB2_sa : IsSelfAdjoint (B ^ 2) := hB_sa.pow 2
  have hC2_sa : IsSelfAdjoint (C ^ 2) := hC_sa.pow 2
  have hB2_norm : ‖B ^ 2‖ = ‖B‖ ^ 2 := by
    rw [sq]
    nth_rw 1 [← hB_sa.star_eq]
    rw [CStarRing.norm_star_mul_self, sq]
  have hC2_norm : ‖C ^ 2‖ = ‖C‖ ^ 2 := by
    rw [sq]
    nth_rw 1 [← hC_sa.star_eq]
    rw [CStarRing.norm_star_mul_self, sq]
  have hprop := (norm_add_le_sqrt_norm_modulus_sq_add (B ^ 2) (C ^ 2)).1.trans
    (norm_add_le_sqrt_norm_modulus_sq_add (B ^ 2) (C ^ 2)).2.1
  rw [hB2_sa.adjoint_eq, hB2_norm, hC2_norm, show (‖B‖ ^ 2) ^ 2 = ‖B‖ ^ 4 by ring,
    show (‖C‖ ^ 2) ^ 2 = ‖C‖ ^ 4 by ring] at hprop
  have h1 : (1 / 4 : ℝ) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤
      (1 / 2 : ℝ) *
        √(2 * A.numericalRadius ^ 4 +
          (1 / 8 : ℝ) * ‖((A + A†) ^ 2) ∘L ((A - A†) ^ 2)‖) := by
    rw [hadd_mod, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hpow4 : ‖B‖ ^ 4 + ‖C‖ ^ 4 ≤ 2 * A.numericalRadius ^ 4 := by
      have hB4 := pow_le_pow_left₀ (norm_nonneg B) hB_le 4
      have hC4 := pow_le_pow_left₀ (norm_nonneg C) hC_le 4
      linarith
    have hsqrt : √(‖B‖ ^ 4 + ‖C‖ ^ 4 + 2 * ‖(B ^ 2) ∘L (C ^ 2)‖) ≤
        √(2 * A.numericalRadius ^ 4 +
          (1 / 8 : ℝ) * ‖((A + A†) ^ 2) ∘L ((A - A†) ^ 2)‖) := by
      refine Real.sqrt_le_sqrt ?_
      rw [← hnorm_prod]
      linarith
    linarith
  have h2 : (1 / 2 : ℝ) *
        √(2 * A.numericalRadius ^ 4 +
          (1 / 8 : ℝ) * ‖((A + A†) ^ 2) ∘L ((A - A†) ^ 2)‖) ≤
      A.numericalRadius ^ 2 := by
    rw [← hnorm_prod]
    have hBC : ‖(B ^ 2) ∘L (C ^ 2)‖ ≤ ‖B‖ ^ 2 * ‖C‖ ^ 2 := by
      calc ‖(B ^ 2) ∘L (C ^ 2)‖ ≤ ‖B ^ 2‖ * ‖C ^ 2‖ := opNorm_comp_le _ _
        _ = ‖B‖ ^ 2 * ‖C‖ ^ 2 := by rw [hB2_norm, hC2_norm]
    have hBC_w : ‖B‖ ^ 2 * ‖C‖ ^ 2 ≤ A.numericalRadius ^ 4 := by
      have hB2 := pow_le_pow_left₀ (norm_nonneg B) hB_le 2
      have hC2 := pow_le_pow_left₀ (norm_nonneg C) hC_le 2
      nlinarith [sq_nonneg A.numericalRadius]
    have hsqrt : √(2 * A.numericalRadius ^ 4 + 2 * ‖(B ^ 2) ∘L (C ^ 2)‖) ≤
        2 * A.numericalRadius ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    linarith
  exact ⟨h1, h2⟩

end Proposition21AndTheorem23

end Papers.arxiv_2011_08443
