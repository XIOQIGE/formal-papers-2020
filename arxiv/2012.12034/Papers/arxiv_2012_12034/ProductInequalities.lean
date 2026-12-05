module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Kais Feki, Kallol Paul,
   "Numerical radius inequalities for products and sums of semi-Hilbertian space operators",
   arXiv:2012.12034v1, https://arxiv.org/abs/2012.12034. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12034.BlockOperators

/-!
# Section 2: $A$-Numerical Radius Inequalities for Products of Operators

This module formalizes all product inequalities from Section 2 (`\label{s2}`) of
`arXiv:2012.12034` (*Numerical radius inequalities for products and sums of semi-Hilbertian space
operators*, by Pintu Bhunia, Kais Feki, and Kallol Paul):

- **Theorem 2.2** (`\label{theo2prod}`):
  $\omega_A(TS) \le \|T\|_A \omega_A(S) + \frac{1}{2} \omega_A(TS \pm S T^{\sharp_A})$
  for $T, S \in \mathcal{B}_A(\mathcal{H})$.
- **Remark 2.3**:
  $\omega_A(TS \pm S T^{\sharp_A}) \le 2 \|T\|_A \omega_A(S)$, showing that Theorem 2.2 refines
  $\omega_A(TS) \le 2 \|T\|_A \omega_A(S)$.
- **Theorem 2.6** (`\label{thk}`):
  $\omega_A(TS) \le \frac{1}{2} \omega_A(ST) + \frac{1}{4}(\|T\|_A \|S\|_A + \|TS\|_A)$
  for $T, S \in \mathcal{B}_A(\mathcal{H})$.
- **Corollary 2.8** (`\label{rcc1}`):
  $\omega_A(TS) \le \frac{1}{2}(\omega_A(ST) + \|T\|_A \|S\|_A)$.
- **Amended Theorem 2.9** (`\label{theo3prod}`) & **Corollary 2.10** (`\label{c}`):
  for $A$-positive $T$ and $S \in \mathcal{B}_{A^{1/2}}(\mathcal{H})$,
  $\omega_A(TS) \le \frac{1}{2} \|T\|_A (\|S\|_A + \omega_A(S)) \le \frac{3}{2} \|T\|_A \omega_A(S)$
  (and likewise for $\omega_A(ST)$), repairing the over-claimed bound $\|T\|_A \omega_A(S)$ at
  `main.tex:462,481` (where $\|T - \alpha \|T\|_A I\|_A \le \max(\alpha, 1 - \alpha) \|T\|_A$,
  minimized at $\alpha = \frac{1}{2}$).

## Main declarations

- `Papers.«arxiv-2012.12034».theorem_2_2_sub`, `Papers.«arxiv-2012.12034».theorem_2_2_add`,
  `Papers.«arxiv-2012.12034».theorem_2_2`: Theorem 2.2 (`\label{theo2prod}`).
- `Papers.«arxiv-2012.12034».remark_2_3`: Remark 2.3.
- `Papers.«arxiv-2012.12034».theorem_2_6`: Theorem 2.6 (`\label{thk}`).
- `Papers.«arxiv-2012.12034».corollary_2_8`: Corollary 2.8 (`\label{rcc1}`).
- `Papers.«arxiv-2012.12034».theorem_2_9_repaired`:
  Amended Theorem 2.9 (`\label{theo3prod}`).
- `Papers.«arxiv-2012.12034».corollary_2_10_repaired`: Amended Corollary 2.10 (`\label{c}`).
-/

@[expose] public section

namespace Papers.arxiv_2012_12034

open scoped ComplexConjugate InnerProduct InnerProductSpace
open Complex ContinuousLinearMap

section ProductInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isSemiBounded_zero (A : H →L[ℂ] H) : A.IsSemiBounded 0 :=
  ⟨0, le_rfl, fun x ↦ by simp⟩

omit [CompleteSpace H] in
private theorem isSemiBounded_one (A : H →L[ℂ] H) : A.IsSemiBounded 1 :=
  ⟨1, zero_le_one, fun x ↦ by simp⟩

private lemma semiNumericalRadius_commutator_symm {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S) =
      A.semiNumericalRadius (T ∘L S - S ∘L A.semiAdjoint T) := by
  have hTadj := hasSemiAdjoint_semiAdjoint hA hT
  have hSadj := hasSemiAdjoint_semiAdjoint hA hS
  have hb1 : A.IsSemiBounded (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S) :=
    ((hSadj.comp hTadj).sub (hT.comp hSadj)).isSemiBounded hA
  have hb2 : A.IsSemiBounded (T ∘L S - S ∘L A.semiAdjoint T) :=
    ((hT.comp hS).sub (hS.comp hTadj)).isSemiBounded hA
  have hinner (x : H) :
      ‖⟪x, A ((A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S) x)⟫_ℂ‖ =
        ‖⟪x, A ((T ∘L S - S ∘L A.semiAdjoint T) x)⟫_ℂ‖ := by
    have h1 : ⟪x, A (A.semiAdjoint S (A.semiAdjoint T x))⟫_ℂ = ⟪T (S x), A x⟫_ℂ := by
      rw [deformedInner_semiAdjoint_right hA hS x (A.semiAdjoint T x),
        deformedInner_semiAdjoint_right hA hT (S x) x]
    have h2 : ⟪x, A (T (A.semiAdjoint S x))⟫_ℂ = ⟪S (A.semiAdjoint T x), A x⟫_ℂ := by
      rw [← deformedInner_semiAdjoint_left hA hT x (A.semiAdjoint S x),
        deformedInner_semiAdjoint_right hA hS (A.semiAdjoint T x) x]
    have hconj : starRingEnd ℂ ⟪x, A ((T ∘L S - S ∘L A.semiAdjoint T) x)⟫_ℂ =
        ⟪x, A ((A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S) x)⟫_ℂ := by
      simp only [sub_apply, comp_apply, map_sub, inner_sub_right]
      rw [h1, h2, inner_conj_symm, inner_conj_symm,
        (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm,
        (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm]
    rw [← hconj, RCLike.norm_conj]
  apply le_antisymm
  · rw [semiNumericalRadius_le_iff hA hb1 (semiNumericalRadius_nonneg A _)]
    intro x hx
    rw [hinner x]
    exact norm_deformedInner_self_le_semiNumericalRadius hA hb2 hx
  · rw [semiNumericalRadius_le_iff hA hb2 (semiNumericalRadius_nonneg A _)]
    intro x hx
    rw [← hinner x]
    exact norm_deformedInner_self_le_semiNumericalRadius hA hb1 hx

/-- **Theorem 2.2** (minus branch, `\label{theo2prod}`):
$\omega_A(TS) \le \|T\|_A \omega_A(S) + \frac{1}{2} \omega_A(TS - S T^{\sharp_A})$. -/
theorem theorem_2_2_sub {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T ∘L S) ≤
      A.deformedOpSeminorm T * A.semiNumericalRadius S +
        (1 / 2 : ℝ) * A.semiNumericalRadius (T ∘L S - S ∘L A.semiAdjoint T) := by
  have hTS : A.HasSemiAdjoint (T ∘L S) := hT.comp hS
  have hTb : A.IsSemiBounded T := hT.isSemiBounded hA
  have hTadj := hasSemiAdjoint_semiAdjoint hA hT
  have hSadj := hasSemiAdjoint_semiAdjoint hA hS
  rw [semiNumericalRadius_eq_iSup_deformedOpSeminorm_aRealPart hA hTS]
  refine ciSup_le fun θ ↦ ?_
  let e : ℂ := exp ((θ : ℂ) * I)
  have he_norm : ‖e‖ = 1 := norm_exp_ofReal_mul_I θ
  have hre_sa : A.IsSemiSelfAdjoint (aRealPart A (e • (T ∘L S))) :=
    isSemiSelfAdjoint_aRealPart hA (hTS.smul e)
  rw [(lemma_2_1 hA hre_sa).1]
  have hsplit : aRealPart A (e • (T ∘L S)) =
      T ∘L aRealPart A (e • S) +
        (((1 / 2 : ℂ) * starRingEnd ℂ e)) •
          (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S) := by
    rw [aRealPart_def, aRealPart_def, semiAdjoint_smul e hTS, semiAdjoint_comp hT hS,
      semiAdjoint_smul e hS, comp_smul, comp_add, comp_smul, comp_smul, smul_sub]
    ext x
    simp only [smul_apply, add_apply, sub_apply, comp_apply, Complex.star_def]
    module
  have hreS_bdd : A.IsSemiBounded (aRealPart A (e • S)) :=
    (isSemiSelfAdjoint_hasSemiAdjoint hA
      (isSemiSelfAdjoint_aRealPart hA (hS.smul e))).isSemiBounded hA
  have hb1 : A.IsSemiBounded (T ∘L aRealPart A (e • S)) := hTb.comp hreS_bdd
  have hb2 : A.IsSemiBounded ((((1 / 2 : ℂ) * starRingEnd ℂ e)) •
      (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S)) :=
    ((hSadj.comp hTadj).sub (hT.comp hSadj)).isSemiBounded hA |>.smul _
  have hT_nonneg : 0 ≤ A.deformedOpSeminorm T := deformedOpSeminorm_nonneg A T
  rw [hsplit]
  calc A.semiNumericalRadius (T ∘L aRealPart A (e • S) +
          (((1 / 2 : ℂ) * starRingEnd ℂ e)) •
            (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S))
      ≤ A.semiNumericalRadius (T ∘L aRealPart A (e • S)) +
          A.semiNumericalRadius ((((1 / 2 : ℂ) * starRingEnd ℂ e)) •
            (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S)) :=
        semiNumericalRadius_add_le hA hb1 hb2
    _ ≤ A.deformedOpSeminorm (T ∘L aRealPart A (e • S)) +
          ‖(1 / 2 : ℂ) * starRingEnd ℂ e‖ *
            A.semiNumericalRadius (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S) := by
        gcongr
        · exact semiNumericalRadius_le_deformedOpSeminorm hA hb1
        · rw [semiNumericalRadius_smul]
    _ ≤ A.deformedOpSeminorm T * A.deformedOpSeminorm (aRealPart A (e • S)) +
          (1 / 2 : ℝ) *
            A.semiNumericalRadius (A.semiAdjoint S ∘L A.semiAdjoint T - T ∘L A.semiAdjoint S) := by
        have hnorm_c : ‖(1 / 2 : ℂ) * starRingEnd ℂ e‖ = 1 / 2 := by
          rw [norm_mul, RCLike.norm_conj, he_norm, mul_one]
          norm_num
        rw [hnorm_c]
        gcongr
        exact deformedOpSeminorm_comp_le hTb hreS_bdd
    _ ≤ A.deformedOpSeminorm T * A.semiNumericalRadius S +
          (1 / 2 : ℝ) * A.semiNumericalRadius (T ∘L S - S ∘L A.semiAdjoint T) := by
        rw [semiNumericalRadius_commutator_symm hA hT hS]
        gcongr
        rw [semiNumericalRadius_eq_iSup_deformedOpSeminorm_aRealPart hA hS]
        refine le_ciSup
          (f := fun φ : ℝ ↦ A.deformedOpSeminorm (aRealPart A (exp ((φ : ℂ) * I) • S))) ?_ θ
        refine ⟨A.semiNumericalRadius S, ?_⟩
        rintro _ ⟨φ, rfl⟩
        dsimp only
        have hφ_sa := isSemiSelfAdjoint_aRealPart hA (hS.smul (exp ((φ : ℂ) * I)))
        rw [(lemma_2_1 hA hφ_sa).1, aRealPart_def, semiNumericalRadius_smul]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf]
        have hφb := (hS.smul (exp ((φ : ℂ) * I))).isSemiBounded hA
        have hφadjb :=
          (hasSemiAdjoint_semiAdjoint hA (hS.smul (exp ((φ : ℂ) * I)))).isSemiBounded hA
        calc (1 / 2 : ℝ) * A.semiNumericalRadius
                (exp ((φ : ℂ) * I) • S + A.semiAdjoint (exp ((φ : ℂ) * I) • S))
            ≤ (1 / 2 : ℝ) * (A.semiNumericalRadius (exp ((φ : ℂ) * I) • S) +
                A.semiNumericalRadius (A.semiAdjoint (exp ((φ : ℂ) * I) • S))) := by
              gcongr; exact semiNumericalRadius_add_le hA hφb hφadjb
          _ = A.semiNumericalRadius (exp ((φ : ℂ) * I) • S) := by
              rw [semiNumericalRadius_semiAdjoint hA (hS.smul _)]; ring
          _ = ‖exp ((φ : ℂ) * I)‖ * A.semiNumericalRadius S := semiNumericalRadius_smul _ _ _
          _ = A.semiNumericalRadius S := by rw [norm_exp_ofReal_mul_I, one_mul]

/-- **Theorem 2.2** (plus branch, `\label{theo2prod}`):
$\omega_A(TS) \le \|T\|_A \omega_A(S) + \frac{1}{2} \omega_A(TS + S T^{\sharp_A})$. -/
theorem theorem_2_2_add {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T ∘L S) ≤
      A.deformedOpSeminorm T * A.semiNumericalRadius S +
        (1 / 2 : ℝ) * A.semiNumericalRadius (T ∘L S + S ∘L A.semiAdjoint T) := by
  have h := theorem_2_2_sub hA (hT.smul I) hS
  have h1 : (I • T) ∘L S = I • (T ∘L S) := smul_comp I T S
  have h2 : (I • T) ∘L S - S ∘L A.semiAdjoint (I • T) =
      I • (T ∘L S + S ∘L A.semiAdjoint T) := by
    rw [smul_comp, semiAdjoint_smul I hT, Complex.star_def, Complex.conj_I, neg_smul, comp_neg,
      comp_smul, sub_neg_eq_add, smul_add]
  rw [h2, h1, semiNumericalRadius_smul, semiNumericalRadius_smul,
    deformedOpSeminorm_smul (hT := hT.isSemiBounded hA), norm_I, one_mul, one_mul, one_mul] at h
  exact h

/-- **Theorem 2.2** (`\label{theo2prod}`): Let $T, S \in \mathcal{B}_A(\mathcal{H})$. Then
$\omega_A(TS) \le \|T\|_A \omega_A(S) + \frac{1}{2} \omega_A(TS \pm S T^{\sharp_A})$. -/
theorem theorem_2_2 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T ∘L S) ≤
      A.deformedOpSeminorm T * A.semiNumericalRadius S +
        (1 / 2 : ℝ) * A.semiNumericalRadius (T ∘L S + S ∘L A.semiAdjoint T) ∧
    A.semiNumericalRadius (T ∘L S) ≤
      A.deformedOpSeminorm T * A.semiNumericalRadius S +
        (1 / 2 : ℝ) * A.semiNumericalRadius (T ∘L S - S ∘L A.semiAdjoint T) :=
  ⟨theorem_2_2_add hA hT hS, theorem_2_2_sub hA hT hS⟩

/-- **Remark 2.3** (`main.tex:198-203`):
$\omega_A(TS \pm S T^{\sharp_A}) \le 2 \|T\|_A \omega_A(S)$, so Theorem 2.2 improves
$\omega_A(TS) \le 2 \|T\|_A \omega_A(S)$. -/
theorem remark_2_3 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T ∘L S + S ∘L A.semiAdjoint T) ≤
      2 * A.deformedOpSeminorm T * A.semiNumericalRadius S ∧
    A.semiNumericalRadius (T ∘L S - S ∘L A.semiAdjoint T) ≤
      2 * A.deformedOpSeminorm T * A.semiNumericalRadius S := by
  have hSb := hS.isSemiBounded hA
  have hwS_nonneg : 0 ≤ A.semiNumericalRadius S := semiNumericalRadius_nonneg A S
  have hplus (U : H →L[ℂ] H) (hU : A.HasSemiAdjoint U) :
      A.semiNumericalRadius (U ∘L S + S ∘L A.semiAdjoint U) ≤
        2 * A.deformedOpSeminorm U * A.semiNumericalRadius S := by
    have hUb := hU.isSemiBounded hA
    have hUadjb := (hasSemiAdjoint_semiAdjoint hA hU).isSemiBounded hA
    have hsum_bdd : A.IsSemiBounded (U ∘L S + S ∘L A.semiAdjoint U) :=
      (hUb.comp hSb).add hA (hSb.comp hUadjb)
    rw [semiNumericalRadius_le_iff hA hsum_bdd
      (mul_nonneg (mul_nonneg (by norm_num) (deformedOpSeminorm_nonneg A U)) hwS_nonneg)]
    intro x hx
    have hpol (u v : H) :
        ‖⟪u, A (S v)⟫_ℂ + ⟪v, A (S u)⟫_ℂ‖ ≤
          A.semiNumericalRadius S * (A.deformedNorm u ^ 2 + A.deformedNorm v ^ 2) := by
      have hid : (2 : ℂ) * (⟪u, A (S v)⟫_ℂ + ⟪v, A (S u)⟫_ℂ) =
          ⟪u + v, A (S (u + v))⟫_ℂ - ⟪u - v, A (S (u - v))⟫_ℂ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        ring
      have hpar : A.deformedNorm (u + v) ^ 2 + A.deformedNorm (u - v) ^ 2 =
          2 * (A.deformedNorm u ^ 2 + A.deformedNorm v ^ 2) := by
        rw [sq_deformedNorm hA, sq_deformedNorm hA, sq_deformedNorm hA, sq_deformedNorm hA]
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        ring
      have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hle : 2 * ‖⟪u, A (S v)⟫_ℂ + ⟪v, A (S u)⟫_ℂ‖ ≤
          2 * (A.semiNumericalRadius S * (A.deformedNorm u ^ 2 + A.deformedNorm v ^ 2)) := by
        calc 2 * ‖⟪u, A (S v)⟫_ℂ + ⟪v, A (S u)⟫_ℂ‖
            = ‖(2 : ℂ) * (⟪u, A (S v)⟫_ℂ + ⟪v, A (S u)⟫_ℂ)‖ := by rw [norm_mul, h2_norm]
          _ = ‖⟪u + v, A (S (u + v))⟫_ℂ - ⟪u - v, A (S (u - v))⟫_ℂ‖ := by rw [hid]
          _ ≤ ‖⟪u + v, A (S (u + v))⟫_ℂ‖ + ‖⟪u - v, A (S (u - v))⟫_ℂ‖ := norm_sub_le _ _
          _ ≤ A.semiNumericalRadius S * A.deformedNorm (u + v) ^ 2 +
                A.semiNumericalRadius S * A.deformedNorm (u - v) ^ 2 :=
              add_le_add (norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hSb (u + v))
                (norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hSb (u - v))
          _ = A.semiNumericalRadius S *
                (A.deformedNorm (u + v) ^ 2 + A.deformedNorm (u - v) ^ 2) := by ring
          _ = 2 * (A.semiNumericalRadius S * (A.deformedNorm u ^ 2 + A.deformedNorm v ^ 2)) := by
              rw [hpar]; ring
      linarith
    by_cases hU0 : A.deformedOpSeminorm U = 0
    · have hu0 : A.deformedNorm (A.semiAdjoint U x) = 0 := by
        have h := deformedNorm_apply_le hUadjb x
        rw [deformedOpSeminorm_semiAdjoint hA hU, hU0, zero_mul] at h
        exact le_antisymm h (deformedNorm_nonneg _ _)
      have hterm1 : ⟪x, A ((U ∘L S) x)⟫_ℂ = 0 := by
        rw [comp_apply, ← deformedInner_semiAdjoint_left hA hU]
        have h0 := norm_deformedInner_le hA (A.semiAdjoint U x) (S x)
        rw [hu0, zero_mul, norm_le_zero_iff] at h0
        exact h0
      have hterm2 : ⟪x, A ((S ∘L A.semiAdjoint U) x)⟫_ℂ = 0 := by
        have h0 := norm_deformedInner_le hA x (S (A.semiAdjoint U x))
        have hS0 : A.deformedNorm (S (A.semiAdjoint U x)) = 0 := by
          have h := deformedNorm_apply_le hSb (A.semiAdjoint U x)
          rw [hu0, mul_zero] at h
          exact le_antisymm h (deformedNorm_nonneg _ _)
        rw [hS0, mul_zero, norm_le_zero_iff] at h0
        simpa [comp_apply] using h0
      simp only [add_apply, map_add, inner_add_right, hterm1, hterm2, add_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (deformedOpSeminorm_nonneg A U)) hwS_nonneg
    · have hU_pos : 0 < A.deformedOpSeminorm U :=
        lt_of_le_of_ne (deformedOpSeminorm_nonneg A U) (Ne.symm hU0)
      let V : H →L[ℂ] H := ((A.deformedOpSeminorm U : ℂ)⁻¹) • U
      have hV : A.HasSemiAdjoint V := hU.smul _
      have hV_norm : A.deformedOpSeminorm V = 1 := by
        rw [deformedOpSeminorm_smul (hT := hUb), norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hU_pos.le, inv_mul_cancel₀ hU0]
      have hVadj_norm : A.deformedOpSeminorm (A.semiAdjoint V) = 1 := by
        rw [deformedOpSeminorm_semiAdjoint hA hV, hV_norm]
      have heq : ⟪x, A ((V ∘L S + S ∘L A.semiAdjoint V) x)⟫_ℂ =
          ⟪A.semiAdjoint V x, A (S x)⟫_ℂ + ⟪x, A (S (A.semiAdjoint V x))⟫_ℂ := by
        simp only [add_apply, comp_apply, map_add, inner_add_right]
        rw [deformedInner_semiAdjoint_left hA hV x (S x)]
      have hV_bound : ‖⟪x, A ((V ∘L S + S ∘L A.semiAdjoint V) x)⟫_ℂ‖ ≤
          2 * A.semiNumericalRadius S := by
        rw [heq]
        have hu : A.deformedNorm (A.semiAdjoint V x) ^ 2 ≤ 1 := by
          calc A.deformedNorm (A.semiAdjoint V x) ^ 2
              ≤ (A.deformedOpSeminorm (A.semiAdjoint V) * A.deformedNorm x) ^ 2 :=
                pow_le_pow_left₀ (deformedNorm_nonneg _ _)
                  (deformedNorm_apply_le ((hasSemiAdjoint_semiAdjoint hA hV).isSemiBounded hA) x) 2
            _ = 1 := by rw [hVadj_norm, hx, mul_one, one_pow]
        have hv : A.deformedNorm x ^ 2 = 1 := by rw [hx, one_pow]
        calc ‖⟪A.semiAdjoint V x, A (S x)⟫_ℂ + ⟪x, A (S (A.semiAdjoint V x))⟫_ℂ‖
            ≤ A.semiNumericalRadius S *
                (A.deformedNorm (A.semiAdjoint V x) ^ 2 + A.deformedNorm x ^ 2) := hpol _ _
          _ ≤ A.semiNumericalRadius S * (1 + 1) := by gcongr; linarith
          _ = 2 * A.semiNumericalRadius S := by ring
      have hscale : U ∘L S + S ∘L A.semiAdjoint U =
          (A.deformedOpSeminorm U : ℂ) • (V ∘L S + S ∘L A.semiAdjoint V) := by
        dsimp only [V]
        have hinv : (A.deformedOpSeminorm U : ℂ) * (A.deformedOpSeminorm U : ℂ)⁻¹ = 1 :=
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hU0)
        rw [smul_comp, semiAdjoint_smul _ hU, Complex.star_def, map_inv₀, Complex.conj_ofReal,
          comp_smul, smul_add, smul_smul, hinv, one_smul, smul_smul, hinv, one_smul]
      rw [hscale, smul_apply, map_smul, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hU_pos.le]
      calc A.deformedOpSeminorm U * ‖⟪x, A ((V ∘L S + S ∘L A.semiAdjoint V) x)⟫_ℂ‖
          ≤ A.deformedOpSeminorm U * (2 * A.semiNumericalRadius S) :=
            mul_le_mul_of_nonneg_left hV_bound hU_pos.le
        _ = 2 * A.deformedOpSeminorm U * A.semiNumericalRadius S := by ring
  refine ⟨hplus T hT, ?_⟩
  have hminus := hplus (I • T) (hT.smul I)
  have h1 : (I • T) ∘L S + S ∘L A.semiAdjoint (I • T) =
      I • (T ∘L S - S ∘L A.semiAdjoint T) := by
    rw [smul_comp, semiAdjoint_smul I hT, Complex.star_def, Complex.conj_I, neg_smul, comp_neg,
      comp_smul, ← sub_eq_add_neg, smul_sub]
  rw [h1, semiNumericalRadius_smul, deformedOpSeminorm_smul (hT := hT.isSemiBounded hA),
    norm_I, one_mul, one_mul] at hminus
  exact hminus

private theorem gelfandRadius_smul_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (c : ℂ) (L : E →L[ℂ] E) :
    gelfandRadius (c • L) = ‖c‖ * gelfandRadius L := by
  refine tendsto_nhds_unique (tendsto_gelfandRadius' (c • L)) ?_
  refine ((tendsto_gelfandRadius' L).const_mul ‖c‖).congr fun n ↦ ?_
  rw [smul_pow, norm_smul, norm_pow c,
    Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (norm_nonneg _),
    Real.pow_rpow_inv_natCast (norm_nonneg c) n.ne_zero]

private theorem theorem_2_6_unscaled {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T ∘L S) ≤
      (1 / 2 : ℝ) * A.semiNumericalRadius (S ∘L T) +
        (1 / 4 : ℝ) * A.deformedOpSeminorm (S ∘L A.semiAdjoint S + A.semiAdjoint T ∘L T) := by
  have hTS : A.HasSemiAdjoint (T ∘L S) := hT.comp hS
  have hST : A.HasSemiAdjoint (S ∘L T) := hS.comp hT
  have hTb : A.IsSemiBounded T := hT.isSemiBounded hA
  have hSb : A.IsSemiBounded S := hS.isSemiBounded hA
  have hTadj := hasSemiAdjoint_semiAdjoint hA hT
  have hSadj := hasSemiAdjoint_semiAdjoint hA hS
  have hTadjb := hTadj.isSemiBounded hA
  have hSadjb := hSadj.isSemiBounded hA
  rw [semiNumericalRadius_eq_iSup_deformedOpSeminorm_aRealPart hA hTS]
  refine ciSup_le fun θ ↦ ?_
  let e : ℂ := exp ((θ : ℂ) * I)
  have he_norm : ‖e‖ = 1 := norm_exp_ofReal_mul_I θ
  have he_mul : e * starRingEnd ℂ e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm, one_pow, Complex.ofReal_one]
  have hre_sa : A.IsSemiSelfAdjoint (aRealPart A (e • (T ∘L S))) :=
    isSemiSelfAdjoint_aRealPart hA (hTS.smul e)
  rw [(lemma_2_1 hA hre_sa).1, (lemma_2_1 hA hre_sa).2, aRealPart_def]
  set Z : H →L[ℂ] H := e • (T ∘L S) + starRingEnd ℂ e • (A.semiAdjoint S ∘L A.semiAdjoint T)
  have hZ_bdd : A.IsSemiBounded Z :=
    ((hT.comp hS).smul e |>.add ((hSadj.comp hTadj).smul _)).isSemiBounded hA
  have hZ_half : aSpectralRadius A (((1 / 2 : ℂ)) • (e • (T ∘L S) +
      A.semiAdjoint (e • (T ∘L S)))) = (1 / 2 : ℝ) * aSpectralRadius A Z := by
    have hZ_eq : ((1 / 2 : ℂ)) • (e • (T ∘L S) + A.semiAdjoint (e • (T ∘L S))) =
        ((1 / 2 : ℂ)) • Z := by
      rw [semiAdjoint_smul e hTS, semiAdjoint_comp hT hS, Complex.star_def]
    rw [hZ_eq, aSpectralRadius_eq_gelfandRadius_semiInduced hA (hZ_bdd.smul _),
      aSpectralRadius_eq_gelfandRadius_semiInduced hA hZ_bdd,
      semiInduced_smul hA _ hZ_bdd (hZ_bdd.smul _), gelfandRadius_smul_clm]
    norm_num
  rw [hZ_half]
  let X : DirectSumHilbert H →L[ℂ] DirectSumHilbert H := blockOp (e • T) (A.semiAdjoint S) 0 0
  let Y : DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
    blockOp S 0 (starRingEnd ℂ e • A.semiAdjoint T) 0
  have hX_bdd : (diagA A).IsSemiBounded X :=
    isSemiBounded_blockOp hA (hTb.smul e) hSadjb (isSemiBounded_zero A) (isSemiBounded_zero A)
  have hY_bdd : (diagA A).IsSemiBounded Y :=
    isSemiBounded_blockOp hA hSb (isSemiBounded_zero A) (hTadjb.smul _) (isSemiBounded_zero A)
  have hXY : X ∘L Y = diagBlockOp Z 0 := by
    simp only [X, Y, Z, diagBlockOp_def, blockOp_comp, zero_comp, comp_zero, add_zero,
      smul_comp, comp_smul, smul_zero]
  have hYX : Y ∘L X =
      diagBlockOp (e • (S ∘L T)) (starRingEnd ℂ e • (A.semiAdjoint T ∘L A.semiAdjoint S)) +
        offDiagBlockOp (S ∘L A.semiAdjoint S) (A.semiAdjoint T ∘L T) := by
    simp only [X, Y, diagBlockOp_def, offDiagBlockOp_def, blockOp_comp, blockOp_add, comp_zero,
      add_zero, zero_add, smul_comp, comp_smul, smul_smul, he_mul, one_smul]
  have hdiag_bdd : (diagA A).IsSemiBounded
      (diagBlockOp (e • (S ∘L T)) (starRingEnd ℂ e • (A.semiAdjoint T ∘L A.semiAdjoint S))) :=
    isSemiBounded_blockOp hA ((hSb.comp hTb).smul e) (isSemiBounded_zero A)
      (isSemiBounded_zero A) ((hTadjb.comp hSadjb).smul _)
  have hoff_bdd : (diagA A).IsSemiBounded
      (offDiagBlockOp (S ∘L A.semiAdjoint S) (A.semiAdjoint T ∘L T)) :=
    isSemiBounded_blockOp hA (isSemiBounded_zero A) (hSb.comp hSadjb) (hTadjb.comp hTb)
      (isSemiBounded_zero A)
  have hr_bound : aSpectralRadius A Z ≤
      A.semiNumericalRadius (S ∘L T) +
        (1 / 2 : ℝ) * A.deformedOpSeminorm (S ∘L A.semiAdjoint S + A.semiAdjoint T ∘L T) := by
    calc aSpectralRadius A Z
        = aSpectralRadius (diagA A) (diagBlockOp Z 0) :=
          (aSpectralRadius_diagBlockOp_zero hA hZ_bdd).symm
      _ = aSpectralRadius (diagA A) (X ∘L Y) := by rw [hXY]
      _ = aSpectralRadius (diagA A) (Y ∘L X) :=
          aSpectralRadius_comp_comm (nonneg_diagA hA) hX_bdd hY_bdd
      _ ≤ (diagA A).semiNumericalRadius (Y ∘L X) :=
          aSpectralRadius_le_semiNumericalRadius (nonneg_diagA hA) (hY_bdd.comp hX_bdd)
      _ ≤ (diagA A).semiNumericalRadius
            (diagBlockOp (e • (S ∘L T))
              (starRingEnd ℂ e • (A.semiAdjoint T ∘L A.semiAdjoint S))) +
          (diagA A).semiNumericalRadius
            (offDiagBlockOp (S ∘L A.semiAdjoint S) (A.semiAdjoint T ∘L T)) := by
          rw [hYX]; exact semiNumericalRadius_add_le (nonneg_diagA hA) hdiag_bdd hoff_bdd
      _ = max (A.semiNumericalRadius (e • (S ∘L T)))
            (A.semiNumericalRadius (starRingEnd ℂ e • (A.semiAdjoint T ∘L A.semiAdjoint S))) +
          (1 / 2 : ℝ) * A.deformedOpSeminorm (S ∘L A.semiAdjoint S + A.semiAdjoint T ∘L T) := by
          rw [lemma_2_5_a hA ((hSb.comp hTb).smul e) ((hTadjb.comp hSadjb).smul _),
            lemma_2_4 hA (isSemiPositive_self_comp_semiAdjoint hA hS)
              (isSemiPositive_semiAdjoint_comp_self hA hT)]
      _ = A.semiNumericalRadius (S ∘L T) +
          (1 / 2 : ℝ) * A.deformedOpSeminorm (S ∘L A.semiAdjoint S + A.semiAdjoint T ∘L T) := by
          have h1 : A.semiNumericalRadius (e • (S ∘L T)) = A.semiNumericalRadius (S ∘L T) := by
            rw [semiNumericalRadius_smul, he_norm, one_mul]
          have h2 : A.semiNumericalRadius (starRingEnd ℂ e • (A.semiAdjoint T ∘L A.semiAdjoint S)) =
              A.semiNumericalRadius (S ∘L T) := by
            rw [← semiAdjoint_comp hS hT, semiNumericalRadius_smul, RCLike.norm_conj, he_norm,
              one_mul, semiNumericalRadius_semiAdjoint hA hST]
          rw [h1, h2, max_self]
  linarith

/-- **Theorem 2.6** (`\label{thk}`): Let $T, S \in \mathcal{B}_A(\mathcal{H})$. Then
$$\omega_A(TS) \le \frac{1}{2} \omega_A(ST) + \frac{1}{4}\Big(\|T\|_A \|S\|_A + \|TS\|_A\Big).$$ -/
theorem theorem_2_6 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T ∘L S) ≤
      (1 / 2 : ℝ) * A.semiNumericalRadius (S ∘L T) +
        (1 / 4 : ℝ) * (A.deformedOpSeminorm T * A.deformedOpSeminorm S +
          A.deformedOpSeminorm (T ∘L S)) := by
  have hTb := hT.isSemiBounded hA
  have hSb := hS.isSemiBounded hA
  have hTadj := hasSemiAdjoint_semiAdjoint hA hT
  have hSadj := hasSemiAdjoint_semiAdjoint hA hS
  have hTadjb := hTadj.isSemiBounded hA
  have hSadjb := hSadj.isSemiBounded hA
  by_cases hT0 : A.deformedOpSeminorm T = 0
  · have hTS0 : A.deformedOpSeminorm (T ∘L S) = 0 := by
      have h := deformedOpSeminorm_comp_le hTb hSb
      rw [hT0, zero_mul] at h
      exact le_antisymm h (deformedOpSeminorm_nonneg A _)
    have hwTS0 : A.semiNumericalRadius (T ∘L S) = 0 := by
      have h := semiNumericalRadius_le_deformedOpSeminorm hA (hTb.comp hSb)
      rw [hTS0] at h
      exact le_antisymm h (semiNumericalRadius_nonneg A _)
    rw [hwTS0, hT0, hTS0]
    exact add_nonneg (mul_nonneg (by norm_num) (semiNumericalRadius_nonneg A _)) (by norm_num)
  by_cases hS0 : A.deformedOpSeminorm S = 0
  · have hTS0 : A.deformedOpSeminorm (T ∘L S) = 0 := by
      have h := deformedOpSeminorm_comp_le hTb hSb
      rw [hS0, mul_zero] at h
      exact le_antisymm h (deformedOpSeminorm_nonneg A _)
    have hwTS0 : A.semiNumericalRadius (T ∘L S) = 0 := by
      have h := semiNumericalRadius_le_deformedOpSeminorm hA (hTb.comp hSb)
      rw [hTS0] at h
      exact le_antisymm h (semiNumericalRadius_nonneg A _)
    rw [hwTS0, hS0, hTS0]
    exact add_nonneg (mul_nonneg (by norm_num) (semiNumericalRadius_nonneg A _)) (by norm_num)
  have hT_pos : 0 < A.deformedOpSeminorm T :=
    lt_of_le_of_ne (deformedOpSeminorm_nonneg A T) (Ne.symm hT0)
  have hS_pos : 0 < A.deformedOpSeminorm S :=
    lt_of_le_of_ne (deformedOpSeminorm_nonneg A S) (Ne.symm hS0)
  set α : ℝ := Real.sqrt (A.deformedOpSeminorm S / A.deformedOpSeminorm T)
  set β : ℝ := Real.sqrt (A.deformedOpSeminorm T / A.deformedOpSeminorm S)
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hS_pos hT_pos)
  have hβ : 0 < β := Real.sqrt_pos.mpr (div_pos hT_pos hS_pos)
  have hαβ : α * β = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hS_pos.le hT_pos.le), div_mul_div_cancel₀ hT0,
      div_self hS0, Real.sqrt_one]
  have hα_sq : α ^ 2 = A.deformedOpSeminorm S / A.deformedOpSeminorm T :=
    Real.sq_sqrt (div_nonneg hS_pos.le hT_pos.le)
  have hβ_sq : β ^ 2 = A.deformedOpSeminorm T / A.deformedOpSeminorm S :=
    Real.sq_sqrt (div_nonneg hT_pos.le hS_pos.le)
  let T' : H →L[ℂ] H := (α : ℂ) • T
  let S' : H →L[ℂ] H := (β : ℂ) • S
  have hTS_eq : T' ∘L S' = T ∘L S := by
    simp only [T', S', smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul, mul_comm β α, hαβ,
      Complex.ofReal_one, one_smul]
  have hST_eq : S' ∘L T' = S ∘L T := by
    simp only [T', S', smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul, hαβ,
      Complex.ofReal_one, one_smul]
  have hbase := theorem_2_6_unscaled hA (hT.smul (α : ℂ)) (hS.smul (β : ℂ))
  rw [hTS_eq, hST_eq] at hbase
  let P : H →L[ℂ] H := S' ∘L A.semiAdjoint S' + A.semiAdjoint T' ∘L T'
  have hP_pos : A.IsSemiPositive P := by
    rw [isSemiPositive_def, comp_add]
    exact add_nonneg (isSemiPositive_self_comp_semiAdjoint hA (hS.smul _))
      (isSemiPositive_semiAdjoint_comp_self hA (hT.smul _))
  have hP_eq : P =
      ((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) • (S ∘L A.semiAdjoint S) +
      ((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) • (A.semiAdjoint T ∘L T) := by
    simp only [P, T', S', semiAdjoint_smul _ hS, semiAdjoint_smul _ hT, Complex.star_def,
      Complex.conj_ofReal, smul_comp, comp_smul, smul_smul, ← sq, ← Complex.ofReal_pow,
      hα_sq, hβ_sq]
  let U : DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
    blockOp (A.semiAdjoint T') S' 0 0
  let V : DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
    blockOp T' 0 (A.semiAdjoint S') 0
  let M : DirectSumHilbert H →L[ℂ] DirectSumHilbert H :=
    blockOp (((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) • (T ∘L A.semiAdjoint T))
      (T ∘L S) (A.semiAdjoint S ∘L A.semiAdjoint T)
      (((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) • (A.semiAdjoint S ∘L S))
  have hU_bdd : (diagA A).IsSemiBounded U :=
    isSemiBounded_blockOp hA ((hasSemiAdjoint_semiAdjoint hA (hT.smul _)).isSemiBounded hA)
      ((hS.smul _).isSemiBounded hA) (isSemiBounded_zero A) (isSemiBounded_zero A)
  have hV_bdd : (diagA A).IsSemiBounded V :=
    isSemiBounded_blockOp hA ((hT.smul _).isSemiBounded hA) (isSemiBounded_zero A)
      ((hasSemiAdjoint_semiAdjoint hA (hS.smul _)).isSemiBounded hA) (isSemiBounded_zero A)
  have hUV : U ∘L V = diagBlockOp P 0 := by
    simp only [U, V, P, diagBlockOp_def, blockOp_comp, zero_comp, comp_zero, add_zero]
    rw [add_comm]
  have hVU : V ∘L U = M := by
    simp only [U, V, M, T', S', blockOp_comp, semiAdjoint_smul _ hT, semiAdjoint_smul _ hS,
      Complex.star_def, Complex.conj_ofReal, comp_zero, add_zero, smul_comp, comp_smul,
      smul_smul, ← Complex.ofReal_mul, ← sq, ← Complex.ofReal_pow, hα_sq, hβ_sq, hαβ,
      mul_comm β α, Complex.ofReal_one, one_smul]
  have hadj : (A.semiAdjoint (T ∘L S))† ∘L A = A ∘L (T ∘L S) := by
    calc (A.semiAdjoint (T ∘L S))† ∘L A
        = (A.semiAdjoint (T ∘L S))† ∘L A† := by
            rw [(nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq]
      _ = (A ∘L A.semiAdjoint (T ∘L S))† := (adjoint_comp _ _).symm
      _ = ((T ∘L S)† ∘L A)† := by rw [comp_semiAdjoint (hT.comp hS)]
      _ = A† ∘L (T ∘L S)†† := adjoint_comp _ _
      _ = A ∘L (T ∘L S) := by
            rw [(nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq, adjoint_adjoint]
  have hM_sa : (diagA A).IsSemiSelfAdjoint M := by
    refine isSemiSelfAdjoint_blockOp hA ?_ ?_ ?_ ?_
    · rw [isSemiSelfAdjoint_def, comp_smul, IsSelfAdjoint, star_smul, Complex.star_def,
        Complex.conj_ofReal,
        (isSemiPositive_self_comp_semiAdjoint hA hT).isSemiSelfAdjoint.star_eq]
    · rw [isSemiSelfAdjoint_def, comp_smul, IsSelfAdjoint, star_smul, Complex.star_def,
        Complex.conj_ofReal,
        (isSemiPositive_semiAdjoint_comp_self hA hS).isSemiSelfAdjoint.star_eq]
    · rw [← semiAdjoint_comp hT hS]
      exact hadj.symm
    · rw [← semiAdjoint_comp hT hS, comp_semiAdjoint (hT.comp hS)]
  have hP_norm : A.deformedOpSeminorm P ≤
      A.deformedOpSeminorm T * A.deformedOpSeminorm S + A.deformedOpSeminorm (T ∘L S) := by
    have hP_bdd : A.IsSemiBounded P := (isSemiPositive_hasSemiAdjoint hA hP_pos).isSemiBounded hA
    rw [(lemma_2_1 hA hP_pos.isSemiSelfAdjoint).1, (lemma_2_1 hA hP_pos.isSemiSelfAdjoint).2,
      ← aSpectralRadius_diagBlockOp_zero hA hP_bdd, ← hUV,
      aSpectralRadius_comp_comm (nonneg_diagA hA) hU_bdd hV_bdd, hVU,
      ← (lemma_2_1 (nonneg_diagA hA) hM_sa).2, ← (lemma_2_1 (nonneg_diagA hA) hM_sa).1]
    have hM_split : M =
        diagBlockOp
          (((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) • (T ∘L A.semiAdjoint T))
          (((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) • (A.semiAdjoint S ∘L S)) +
        offDiagBlockOp (T ∘L S) (A.semiAdjoint S ∘L A.semiAdjoint T) := by
      simp [M, diagBlockOp_def, offDiagBlockOp_def, blockOp_add]
    have hdiag_bdd : (diagA A).IsSemiBounded (diagBlockOp
        (((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) • (T ∘L A.semiAdjoint T))
        (((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) •
          (A.semiAdjoint S ∘L S))) :=
      isSemiBounded_blockOp hA ((hTb.comp hTadjb).smul _) (isSemiBounded_zero A)
        (isSemiBounded_zero A) ((hSadjb.comp hSb).smul _)
    have hoff_bdd : (diagA A).IsSemiBounded
        (offDiagBlockOp (T ∘L S) (A.semiAdjoint S ∘L A.semiAdjoint T)) :=
      isSemiBounded_blockOp hA (isSemiBounded_zero A) (hTb.comp hSb) (hSadjb.comp hTadjb)
        (isSemiBounded_zero A)
    rw [hM_split]
    calc (diagA A).deformedOpSeminorm
            (diagBlockOp
              (((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) •
                (T ∘L A.semiAdjoint T))
              (((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) •
                (A.semiAdjoint S ∘L S)) +
            offDiagBlockOp (T ∘L S) (A.semiAdjoint S ∘L A.semiAdjoint T))
        ≤ (diagA A).deformedOpSeminorm (diagBlockOp
              (((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) •
                (T ∘L A.semiAdjoint T))
              (((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) •
                (A.semiAdjoint S ∘L S))) +
          (diagA A).deformedOpSeminorm
            (offDiagBlockOp (T ∘L S) (A.semiAdjoint S ∘L A.semiAdjoint T)) :=
          deformedOpSeminorm_add_le (nonneg_diagA hA) hdiag_bdd hoff_bdd
      _ = max (A.deformedOpSeminorm
              (((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) •
                (T ∘L A.semiAdjoint T)))
            (A.deformedOpSeminorm
              (((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) •
                (A.semiAdjoint S ∘L S))) +
          max (A.deformedOpSeminorm (T ∘L S))
            (A.deformedOpSeminorm (A.semiAdjoint S ∘L A.semiAdjoint T)) := by
          rw [lemma_2_5_b_diag hA ((hTb.comp hTadjb).smul _) ((hSadjb.comp hSb).smul _),
            lemma_2_5_b_offDiag hA (hTb.comp hSb) (hSadjb.comp hTadjb)]
      _ = A.deformedOpSeminorm T * A.deformedOpSeminorm S + A.deformedOpSeminorm (T ∘L S) := by
          have hd1 : A.deformedOpSeminorm
              (((A.deformedOpSeminorm S / A.deformedOpSeminorm T : ℝ) : ℂ) •
                (T ∘L A.semiAdjoint T)) =
              A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
            rw [deformedOpSeminorm_smul (hT := hTb.comp hTadjb), Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg hS_pos.le hT_pos.le),
              deformedOpSeminorm_self_comp_semiAdjoint hA hT, sq]
            field_simp [hT0]
          have hd2 : A.deformedOpSeminorm
              (((A.deformedOpSeminorm T / A.deformedOpSeminorm S : ℝ) : ℂ) •
                (A.semiAdjoint S ∘L S)) =
              A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
            rw [deformedOpSeminorm_smul (hT := hSadjb.comp hSb), Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg hT_pos.le hS_pos.le),
              deformedOpSeminorm_semiAdjoint_comp_self hA hS, sq]
            field_simp [hS0]
          have ho : A.deformedOpSeminorm (A.semiAdjoint S ∘L A.semiAdjoint T) =
              A.deformedOpSeminorm (T ∘L S) := by
            rw [← semiAdjoint_comp hT hS, deformedOpSeminorm_semiAdjoint hA (hT.comp hS)]
          rw [hd1, hd2, max_self, ho, max_self]
  linarith

/-- **Corollary 2.8** (`\label{rcc1}`): Let $T, S \in \mathcal{B}_A(\mathcal{H})$. Then
$\omega_A(TS) \le \frac{1}{2}(\omega_A(ST) + \|T\|_A \|S\|_A)$. -/
theorem corollary_2_8 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T ∘L S) ≤
      (1 / 2 : ℝ) * (A.semiNumericalRadius (S ∘L T) +
        A.deformedOpSeminorm T * A.deformedOpSeminorm S) := by
  have h1 := theorem_2_6 hA hT hS
  have h2 := deformedOpSeminorm_comp_le (hT.isSemiBounded hA) (hS.isSemiBounded hA)
  linarith

/-- Upper seminorm bound on $T - \alpha \|T\|_A I$ for $A$-positive $T$ and $\alpha \in [0, 1]$:
$\|T - \alpha \|T\|_A I\|_A \le \max(\alpha, 1 - \alpha) \|T\|_A$
(correcting the over-claimed identity $(1 - \alpha)\|T\|_A$ at `main.tex:481`, which holds only
for $\alpha \in [0, 1/2]$). -/
theorem deformedOpSeminorm_sub_smul_one_le_of_isSemiPositive {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiPositive T) {α : ℝ} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) :
    A.deformedOpSeminorm (T - ((α * A.deformedOpSeminorm T : ℝ) : ℂ) • 1) ≤
      max α (1 - α) * A.deformedOpSeminorm T := by
  have hTb : A.IsSemiBounded T := (isSemiPositive_hasSemiAdjoint hA hT).isSemiBounded hA
  set L : EnergySpace A →L[ℂ] EnergySpace A := A.semiInduced hA T hTb
  have hL_nonneg : 0 ≤ L := (nonneg_semiInduced_iff hA hTb).mpr hT
  have hL_pos : L.IsPositive := nonneg_iff_isPositive.mp hL_nonneg
  have hL_norm : ‖L‖ = A.deformedOpSeminorm T := norm_semiInduced hA T hTb
  have hshift_bdd : A.IsSemiBounded (T - ((α * A.deformedOpSeminorm T : ℝ) : ℂ) • 1) :=
    hTb.sub hA ((isSemiBounded_one A).smul _)
  have hshift_ind : A.semiInduced hA (T - ((α * A.deformedOpSeminorm T : ℝ) : ℂ) • 1) hshift_bdd =
      L - ((α * ‖L‖ : ℝ) : ℂ) • 1 := by
    rw [semiInduced_sub hA hTb ((isSemiBounded_one A).smul _) hshift_bdd,
      semiInduced_smul hA _ (isSemiBounded_one A) ((isSemiBounded_one A).smul _),
      semiInduced_one hA (isSemiBounded_one A), hL_norm]
  rw [← norm_semiInduced hA _ hshift_bdd, hshift_ind, ← hL_norm]
  have hshift_sa : IsSelfAdjoint (L - ((α * ‖L‖ : ℝ) : ℂ) • 1) := by
    rw [isSelfAdjoint_iff', ← star_eq_adjoint, star_sub, star_smul, star_eq_adjoint,
      hL_pos.isSelfAdjoint.adjoint_eq, Complex.star_def, Complex.conj_ofReal, star_one]
  rw [← hshift_sa.numericalRadius_eq_opNorm,
    numericalRadius_le_iff (mul_nonneg (le_max_of_le_left hα0) (norm_nonneg L))]
  intro u hu
  have hre_nonneg : 0 ≤ (⟪u, L u⟫_ℂ).re := hL_pos.re_inner_nonneg_right u
  have hre_le : (⟪u, L u⟫_ℂ).re ≤ ‖L‖ := by
    calc (⟪u, L u⟫_ℂ).re ≤ ‖⟪u, L u⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖L u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖L‖ * ‖u‖) := by gcongr; exact L.le_opNorm u
      _ = ‖L‖ := by rw [hu]; ring
  have him : (⟪u, L u⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪u, L u⟫_ℂ = ⟪u, L u⟫_ℂ := by
      rw [inner_conj_symm]
      exact hL_pos.1 u u
    exact Complex.conj_eq_iff_im.mp hconj
  have hinner0 : ⟪u, (L - ((α * ‖L‖ : ℝ) : ℂ) • 1) u⟫_ℂ =
      ⟪u, L u⟫_ℂ - ((α * ‖L‖ : ℝ) : ℂ) := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, mul_one]
  have hinner : ⟪u, (L - ((α * ‖L‖ : ℝ) : ℂ) • 1) u⟫_ℂ =
      (((⟪u, L u⟫_ℂ).re - α * ‖L‖ : ℝ) : ℂ) := by
    rw [hinner0]
    apply Complex.ext
    · simp
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.ofReal_im, him]
  rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hm1 : α ≤ max α (1 - α) := le_max_left _ _
  have hm2 : 1 - α ≤ max α (1 - α) := le_max_right _ _
  constructor
  · nlinarith [norm_nonneg L]
  · nlinarith [norm_nonneg L]

/-- **Amended Theorem 2.9** (`\label{theo3prod}`): Let
$T, S \in \mathcal{B}_{A^{1/2}}(\mathcal{H})$ with $T$ $A$-positive. Then
$$\omega_A(TS) \le \frac{1}{2} \|T\|_A \big(\|S\|_A + \omega_A(S)\big)
  \le \frac{3}{2} \|T\|_A \omega_A(S)$$
and
$$\omega_A(ST) \le \frac{1}{2} \|T\|_A \big(\|S\|_A + \omega_A(S)\big)
  \le \frac{3}{2} \|T\|_A \omega_A(S).$$
(In the source preprint, `main.tex:481` claims $\|T - \alpha \|T\|_A I\|_A = (1 - \alpha)\|T\|_A$
for all $\alpha \in [0, 1]$ and sets $\alpha = 1$; in reality
$\|T - \alpha \|T\|_A I\|_A \le \max(\alpha, 1 - \alpha) \|T\|_A$, whose minimum on $[0, 1]$ is
attained at $\alpha = \frac{1}{2}$.) -/
theorem theorem_2_9_repaired {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiPositive T) (hS : A.IsSemiBounded S) :
    (A.semiNumericalRadius (T ∘L S) ≤
        (1 / 2 : ℝ) * A.deformedOpSeminorm T * (A.deformedOpSeminorm S + A.semiNumericalRadius S) ∧
      A.semiNumericalRadius (T ∘L S) ≤
        (3 / 2 : ℝ) * A.deformedOpSeminorm T * A.semiNumericalRadius S) ∧
    (A.semiNumericalRadius (S ∘L T) ≤
        (1 / 2 : ℝ) * A.deformedOpSeminorm T * (A.deformedOpSeminorm S + A.semiNumericalRadius S) ∧
      A.semiNumericalRadius (S ∘L T) ≤
        (3 / 2 : ℝ) * A.deformedOpSeminorm T * A.semiNumericalRadius S) := by
  have hTb : A.IsSemiBounded T := (isSemiPositive_hasSemiAdjoint hA hT).isSemiBounded hA
  have hS_nonneg : 0 ≤ A.deformedOpSeminorm S := deformedOpSeminorm_nonneg A S
  have hc_nonneg : 0 ≤ (1 / 2 : ℝ) * A.deformedOpSeminorm T :=
    mul_nonneg (by norm_num) (deformedOpSeminorm_nonneg A T)
  set c : ℂ := (((1 / 2 : ℝ) * A.deformedOpSeminorm T : ℝ) : ℂ)
  have hc_norm : ‖c‖ = (1 / 2 : ℝ) * A.deformedOpSeminorm T := by
    dsimp [c]
    rw [Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
  have hshift_bdd : A.IsSemiBounded (T - c • 1) :=
    hTb.sub hA ((isSemiBounded_one A).smul _)
  have hshift_norm : A.deformedOpSeminorm (T - c • 1) ≤ (1 / 2 : ℝ) * A.deformedOpSeminorm T := by
    have h := deformedOpSeminorm_sub_smul_one_le_of_isSemiPositive hA hT
      (α := 1 / 2) (by norm_num) (by norm_num)
    have hmax : max (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
    rwa [hmax] at h
  have hhalf_S : A.deformedOpSeminorm S ≤ 2 * A.semiNumericalRadius S := by
    linarith [half_deformedOpSeminorm_le_semiNumericalRadius hA hS]
  have hTS_1 : A.semiNumericalRadius (T ∘L S) ≤
      (1 / 2 : ℝ) * A.deformedOpSeminorm T *
        (A.deformedOpSeminorm S + A.semiNumericalRadius S) := by
    have hsplit : T ∘L S = (T - c • 1) ∘L S + c • S := by
      ext x; simp
    calc A.semiNumericalRadius (T ∘L S)
        = A.semiNumericalRadius ((T - c • 1) ∘L S + c • S) := by rw [hsplit]
      _ ≤ A.semiNumericalRadius ((T - c • 1) ∘L S) + A.semiNumericalRadius (c • S) :=
          semiNumericalRadius_add_le hA (hshift_bdd.comp hS) (hS.smul c)
      _ ≤ A.deformedOpSeminorm ((T - c • 1) ∘L S) + ‖c‖ * A.semiNumericalRadius S := by
          rw [semiNumericalRadius_smul]
          gcongr
          exact semiNumericalRadius_le_deformedOpSeminorm hA (hshift_bdd.comp hS)
      _ ≤ A.deformedOpSeminorm (T - c • 1) * A.deformedOpSeminorm S +
            ((1 / 2 : ℝ) * A.deformedOpSeminorm T) * A.semiNumericalRadius S := by
          rw [hc_norm]
          gcongr
          exact deformedOpSeminorm_comp_le hshift_bdd hS
      _ ≤ ((1 / 2 : ℝ) * A.deformedOpSeminorm T) * A.deformedOpSeminorm S +
            ((1 / 2 : ℝ) * A.deformedOpSeminorm T) * A.semiNumericalRadius S := by
          gcongr
      _ = (1 / 2 : ℝ) * A.deformedOpSeminorm T *
            (A.deformedOpSeminorm S + A.semiNumericalRadius S) := by ring
  have hTS_2 : A.semiNumericalRadius (T ∘L S) ≤
      (3 / 2 : ℝ) * A.deformedOpSeminorm T * A.semiNumericalRadius S := by
    calc A.semiNumericalRadius (T ∘L S)
        ≤ (1 / 2 : ℝ) * A.deformedOpSeminorm T *
            (A.deformedOpSeminorm S + A.semiNumericalRadius S) := hTS_1
      _ ≤ (1 / 2 : ℝ) * A.deformedOpSeminorm T *
            (2 * A.semiNumericalRadius S + A.semiNumericalRadius S) := by
          gcongr
      _ = (3 / 2 : ℝ) * A.deformedOpSeminorm T * A.semiNumericalRadius S := by ring
  have hST_1 : A.semiNumericalRadius (S ∘L T) ≤
      (1 / 2 : ℝ) * A.deformedOpSeminorm T *
        (A.deformedOpSeminorm S + A.semiNumericalRadius S) := by
    have hsplit : S ∘L T = S ∘L (T - c • 1) + c • S := by
      ext x; simp
    calc A.semiNumericalRadius (S ∘L T)
        = A.semiNumericalRadius (S ∘L (T - c • 1) + c • S) := by rw [hsplit]
      _ ≤ A.semiNumericalRadius (S ∘L (T - c • 1)) + A.semiNumericalRadius (c • S) :=
          semiNumericalRadius_add_le hA (hS.comp hshift_bdd) (hS.smul c)
      _ ≤ A.deformedOpSeminorm (S ∘L (T - c • 1)) + ‖c‖ * A.semiNumericalRadius S := by
          rw [semiNumericalRadius_smul]
          gcongr
          exact semiNumericalRadius_le_deformedOpSeminorm hA (hS.comp hshift_bdd)
      _ ≤ A.deformedOpSeminorm S * A.deformedOpSeminorm (T - c • 1) +
            ((1 / 2 : ℝ) * A.deformedOpSeminorm T) * A.semiNumericalRadius S := by
          rw [hc_norm]
          gcongr
          exact deformedOpSeminorm_comp_le hS hshift_bdd
      _ ≤ A.deformedOpSeminorm S * ((1 / 2 : ℝ) * A.deformedOpSeminorm T) +
            ((1 / 2 : ℝ) * A.deformedOpSeminorm T) * A.semiNumericalRadius S := by
          gcongr
      _ = (1 / 2 : ℝ) * A.deformedOpSeminorm T *
            (A.deformedOpSeminorm S + A.semiNumericalRadius S) := by ring
  have hST_2 : A.semiNumericalRadius (S ∘L T) ≤
      (3 / 2 : ℝ) * A.deformedOpSeminorm T * A.semiNumericalRadius S := by
    calc A.semiNumericalRadius (S ∘L T)
        ≤ (1 / 2 : ℝ) * A.deformedOpSeminorm T *
            (A.deformedOpSeminorm S + A.semiNumericalRadius S) := hST_1
      _ ≤ (1 / 2 : ℝ) * A.deformedOpSeminorm T *
            (2 * A.semiNumericalRadius S + A.semiNumericalRadius S) := by
          gcongr
      _ = (3 / 2 : ℝ) * A.deformedOpSeminorm T * A.semiNumericalRadius S := by ring
  exact ⟨⟨hTS_1, hTS_2⟩, ⟨hST_1, hST_2⟩⟩

/-- **Amended Corollary 2.10** (`\label{c}`): For $T, S \in \mathcal{B}(\mathcal{H})$ with
$T$ positive,
$$\omega(TS) \le \frac{1}{2} \|T\| \big(\|S\| + \omega(S)\big) \le \frac{3}{2} \|T\| \omega(S)$$
and
$$\omega(ST) \le \frac{1}{2} \|T\| \big(\|S\| + \omega(S)\big) \le \frac{3}{2} \|T\| \omega(S),$$
recovering the classical Abu-Omar–Kittaneh bound $\frac{3}{2}\|T\|\omega(S)$
(`\cite[Cor. 2.6]{A-OK}`). -/
theorem corollary_2_10_repaired {T S : H →L[ℂ] H} (hT : T.IsPositive) :
    ((T ∘L S).numericalRadius ≤ (1 / 2 : ℝ) * ‖T‖ * (‖S‖ + S.numericalRadius) ∧
      (T ∘L S).numericalRadius ≤ (3 / 2 : ℝ) * ‖T‖ * S.numericalRadius) ∧
    ((S ∘L T).numericalRadius ≤ (1 / 2 : ℝ) * ‖T‖ * (‖S‖ + S.numericalRadius) ∧
      (S ∘L T).numericalRadius ≤ (3 / 2 : ℝ) * ‖T‖ * S.numericalRadius) := by
  have h1 : (0 : H →L[ℂ] H) ≤ 1 := zero_le_one
  have hT1 : (1 : H →L[ℂ] H).IsSemiPositive T := by
    rw [isSemiPositive_def]
    convert nonneg_iff_isPositive.mpr hT using 1
    ext x; simp
  have hS1 : (1 : H →L[ℂ] H).IsSemiBounded S :=
    ⟨‖S‖, norm_nonneg S, fun x ↦ by simpa [deformedNorm_one] using S.le_opNorm x⟩
  have h := theorem_2_9_repaired h1 hT1 hS1
  simpa only [semiNumericalRadius_one_left, deformedOpSeminorm_one] using h

end ProductInequalities

end Papers.arxiv_2012_12034
