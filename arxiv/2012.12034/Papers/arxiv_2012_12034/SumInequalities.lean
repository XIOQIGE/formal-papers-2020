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
public import Papers.arxiv_2012_12034.ClassicalSumInequalities

/-!
# Section 3: $A$-Numerical Radius Inequalities for Sums of Operators

This module formalizes all sum inequalities from Section 3 (`\label{s2}`, `main.tex:514-945`) of
`arXiv:2012.12034` (*Numerical radius inequalities for products and sums of semi-Hilbertian space
operators*, by Pintu Bhunia, Kais Feki, and Kallol Paul):

- **Lemma 3.1** (`\label{leme1}`): semi-inner product Dragomir inequality.
- **Theorem 3.2** (`\label{mai9}`):
  $\omega_A(T+S) \le \sqrt{\frac{1}{2}(\|TT^{\sharp_A}+SS^{\sharp_A}\|_A +
  \|TT^{\sharp_A}-SS^{\sharp_A}\|_A) + \omega_A(ST^{\sharp_A}) + 2\omega_A(T)\omega_A(S)}$.
- **Theorem 3.4** (`\label{001}`):
  $\omega_A(T+S) \le \frac{1}{2}\big[\omega_A(T)+\omega_A(S) +
  \sqrt{(\omega_A(T)-\omega_A(S))^2 + 4\sup_{\theta\in\mathbb{R}}\|\Re_A(e^{i\theta}T)
  \Re_A(e^{i\theta}S)\|_A}\big] \le \omega_A(T)+\omega_A(S)$.
- **Lemma 3.5** (`\label{Lemma:3}`): semi-inner product Buzano inequality.
- **Theorem 3.6** (`\label{mai9}` / `\eqref{derive1}`):
  $\omega_A(T+S) \le \sqrt{\omega_A^2(T) + \omega_A^2(S) + \frac{1}{2}\|T^{\sharp_A}T +
  SS^{\sharp_A}\|_A + \omega_A(ST)}$.
- **Corollary 3.7** (`\label{corr2020}`):
  $\omega_A(T) \le \frac{1}{2}\sqrt{\|TT^{\sharp_A} + T^{\sharp_A}T\|_A + 2\omega_A(T^2)}
  \le \frac{\sqrt{2}}{2}\sqrt{\|T^{\sharp_A}T + TT^{\sharp_A}\|_A}$.
- **Theorem 3.9** (`\label{th-norm}`):
  for $A$-selfadjoint $T, S$,
  $\omega_A(T+S) \le \sqrt{\omega_A^2(T + iS) + \omega_A(ST) + \|T\|_A \|S\|_A}
  \le \omega_A(T) + \omega_A(S)$.
- **Theorem 3.10** (`\label{theo1}`) & **Corollary 3.11**: $4n$-th power bound for $k$-operator
  sums and $k = n = 1$ specialization.
- **Theorem 3.12** (`\label{theo2}`): $2n$-th power norm bound for $k$-operator sums.
- **Theorem 3.13** (`\label{theo3}`) & **Corollary 3.14**: $2n$-th power complex combination
  bound for $k$-operator sums and $k = n = 1$ specialization.

## Main declarations

- `Papers.«arxiv-2012.12034».lemma_3_1`: Lemma 3.1 (`\label{leme1}`).
- `Papers.«arxiv-2012.12034».theorem_3_2`: Theorem 3.2 (`\label{mai9}`).
- `Papers.«arxiv-2012.12034».theorem_3_4`: Theorem 3.4 (`\label{001}`).
- `Papers.«arxiv-2012.12034».lemma_3_5`: Lemma 3.5 (`\label{Lemma:3}`).
- `Papers.«arxiv-2012.12034».theorem_3_6`: Theorem 3.6 (`\eqref{derive1}`).
- `Papers.«arxiv-2012.12034».corollary_3_7`: Corollary 3.7 (`\label{corr2020}`).
- `Papers.«arxiv-2012.12034».theorem_3_9`: Theorem 3.9 (`\label{th-norm}`).
- `Papers.«arxiv-2012.12034».theorem_3_10`, `Papers.«arxiv-2012.12034».corollary_3_11`:
  Theorem 3.10 (`\label{theo1}`) and Corollary 3.11.
- `Papers.«arxiv-2012.12034».theorem_3_12`: Theorem 3.12 (`\label{theo2}`).
- `Papers.«arxiv-2012.12034».theorem_3_13`, `Papers.«arxiv-2012.12034».corollary_3_14`:
  Theorem 3.13 (`\label{theo3}`) and Corollary 3.14.
-/

@[expose] public section

namespace Papers.arxiv_2012_12034

open scoped ComplexConjugate InnerProduct InnerProductSpace
open Complex ContinuousLinearMap

section SumInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inner_energyEmbedding_eq_deformedInner {A : H →L[ℂ] H} (hA : 0 ≤ A) (x y : H) :
    inner ℂ (energyEmbedding A x) (energyEmbedding A y) = ⟪x, A y⟫_ℂ :=
  inner_energyEmbedding hA x y

/-- **Lemma 3.1** (`\label{leme1}`): For any $x, y, z \in \mathcal{H}$,
$$|\langle x, y \rangle_A|^2 + |\langle x, z \rangle_A|^2 \le
  \|x\|_A^2 \Big(\max\{\|y\|_A^2, \|z\|_A^2\} + |\langle y, z \rangle_A|\Big).$$ -/
theorem lemma_3_1 {A : H →L[ℂ] H} (hA : 0 ≤ A) (x y z : H) :
    ‖⟪x, A y⟫_ℂ‖ ^ 2 + ‖⟪x, A z⟫_ℂ‖ ^ 2 ≤
      A.deformedNorm x ^ 2 *
        (max (A.deformedNorm y ^ 2) (A.deformedNorm z ^ 2) + ‖⟪y, A z⟫_ℂ‖) := by
  have h := dragomir_inner_sq_add_le
    (energyEmbedding A x) (energyEmbedding A y) (energyEmbedding A z)
  rwa [inner_energyEmbedding_eq_deformedInner hA, inner_energyEmbedding_eq_deformedInner hA,
    inner_energyEmbedding_eq_deformedInner hA,
    norm_energyEmbedding_eq_deformedNorm hA, norm_energyEmbedding_eq_deformedNorm hA,
    norm_energyEmbedding_eq_deformedNorm hA] at h

omit [CompleteSpace H] in
private lemma norm_deformedInner_add_sq_le (A T S : H →L[ℂ] H) (x : H) :
    ‖⟪x, A ((T + S) x)⟫_ℂ‖ ^ 2 ≤
      ‖⟪x, A (T x)⟫_ℂ‖ ^ 2 + ‖⟪x, A (S x)⟫_ℂ‖ ^ 2 +
        2 * ‖⟪x, A (T x)⟫_ℂ‖ * ‖⟪x, A (S x)⟫_ℂ‖ := by
  have h1 : ‖⟪x, A ((T + S) x)⟫_ℂ‖ ≤ ‖⟪x, A (T x)⟫_ℂ‖ + ‖⟪x, A (S x)⟫_ℂ‖ := by
    simp only [add_apply, map_add, inner_add_right]
    exact norm_add_le _ _
  calc ‖⟪x, A ((T + S) x)⟫_ℂ‖ ^ 2
      ≤ (‖⟪x, A (T x)⟫_ℂ‖ + ‖⟪x, A (S x)⟫_ℂ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖⟪x, A (T x)⟫_ℂ‖ ^ 2 + ‖⟪x, A (S x)⟫_ℂ‖ ^ 2 +
          2 * ‖⟪x, A (T x)⟫_ℂ‖ * ‖⟪x, A (S x)⟫_ℂ‖ := by ring

/-- **Theorem 3.2** (`\label{mai9}`): Let $T, S \in \mathcal{B}_A(\mathcal{H})$. Then
$$\omega_A(T+S) \le \sqrt{ \frac{1}{2}\Big( \|TT^{\sharp_A}+SS^{\sharp_A}\|_A +
  \|TT^{\sharp_A}-SS^{\sharp_A}\|_A \Big) + \omega_A(ST^{\sharp_A}) +
  2\omega_A(T)\omega_A(S)}.$$ -/
theorem theorem_3_2 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T + S) ≤
      Real.sqrt ((1 / 2 : ℝ) *
        (A.deformedOpSeminorm (T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) +
          A.deformedOpSeminorm (T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S)) +
        A.semiNumericalRadius (S ∘L A.semiAdjoint T) +
        2 * A.semiNumericalRadius T * A.semiNumericalRadius S) := by
  have hTb := hT.isSemiBounded hA
  have hSb := hS.isSemiBounded hA
  have hTadj := hasSemiAdjoint_semiAdjoint hA hT
  have hSadj := hasSemiAdjoint_semiAdjoint hA hS
  have hTadjb := hTadj.isSemiBounded hA
  have hSadjb := hSadj.isSemiBounded hA
  set R : ℝ := (1 / 2 : ℝ) *
      (A.deformedOpSeminorm (T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) +
        A.deformedOpSeminorm (T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S)) +
      A.semiNumericalRadius (S ∘L A.semiAdjoint T) +
      2 * A.semiNumericalRadius T * A.semiNumericalRadius S
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (by norm_num)
          (add_nonneg (deformedOpSeminorm_nonneg A _) (deformedOpSeminorm_nonneg A _)))
        (semiNumericalRadius_nonneg A _))
      (mul_nonneg (mul_nonneg (by norm_num) (semiNumericalRadius_nonneg A T))
        (semiNumericalRadius_nonneg A S))
  have hsum_sa : A.IsSemiSelfAdjoint (T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) := by
    rw [isSemiSelfAdjoint_def, comp_add]
    exact (isSemiPositive_self_comp_semiAdjoint hA hT).isSemiSelfAdjoint.add
      (isSemiPositive_self_comp_semiAdjoint hA hS).isSemiSelfAdjoint
  have hsub_sa : A.IsSemiSelfAdjoint (T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S) := by
    rw [isSemiSelfAdjoint_def, comp_sub]
    exact (isSemiPositive_self_comp_semiAdjoint hA hT).isSemiSelfAdjoint.sub
      (isSemiPositive_self_comp_semiAdjoint hA hS).isSemiSelfAdjoint
  rw [semiNumericalRadius_le_iff hA (hTb.add hA hSb) (Real.sqrt_nonneg R)]
  intro x hx
  rw [Real.le_sqrt (norm_nonneg _) hR]
  have htri := norm_deformedInner_add_sq_le A T S x
  have hT_adj_norm : ‖⟪x, A (T x)⟫_ℂ‖ = ‖⟪x, A (A.semiAdjoint T x)⟫_ℂ‖ := by
    rw [← deformedInner_semiAdjoint_left hA hT, norm_inner_symm,
      (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm]
  have hS_adj_norm : ‖⟪x, A (S x)⟫_ℂ‖ = ‖⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ := by
    rw [← deformedInner_semiAdjoint_left hA hS, norm_inner_symm,
      (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm]
  have hdrag := lemma_3_1 hA x (A.semiAdjoint T x) (A.semiAdjoint S x)
  rw [hx, one_pow, one_mul] at hdrag
  have hmax : max (A.deformedNorm (A.semiAdjoint T x) ^ 2)
      (A.deformedNorm (A.semiAdjoint S x) ^ 2) =
      (1 / 2 : ℝ) * (A.deformedNorm (A.semiAdjoint T x) ^ 2 +
        A.deformedNorm (A.semiAdjoint S x) ^ 2 +
        |A.deformedNorm (A.semiAdjoint T x) ^ 2 - A.deformedNorm (A.semiAdjoint S x) ^ 2|) := by
    rcases le_total (A.deformedNorm (A.semiAdjoint T x) ^ 2)
      (A.deformedNorm (A.semiAdjoint S x) ^ 2) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hnorm_T : A.deformedNorm (A.semiAdjoint T x) ^ 2 =
      (⟪x, A ((T ∘L A.semiAdjoint T) x)⟫_ℂ).re :=
    (re_deformedInner_self_comp_semiAdjoint hA hT x).symm
  have hnorm_S : A.deformedNorm (A.semiAdjoint S x) ^ 2 =
      (⟪x, A ((S ∘L A.semiAdjoint S) x)⟫_ℂ).re :=
    (re_deformedInner_self_comp_semiAdjoint hA hS x).symm
  have hplus_le : A.deformedNorm (A.semiAdjoint T x) ^ 2 +
      A.deformedNorm (A.semiAdjoint S x) ^ 2 ≤
      A.deformedOpSeminorm (T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) := by
    rw [hnorm_T, hnorm_S, (lemma_2_1 hA hsum_sa).1]
    have hre : (⟪x, A ((T ∘L A.semiAdjoint T) x)⟫_ℂ).re +
        (⟪x, A ((S ∘L A.semiAdjoint S) x)⟫_ℂ).re =
        (⟪x, A ((T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) x)⟫_ℂ).re := by
      simp [add_apply, map_add, inner_add_right]
    rw [hre]
    calc (⟪x, A ((T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) x)⟫_ℂ).re
        ≤ ‖⟪x, A ((T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) x)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ A.semiNumericalRadius (T ∘L A.semiAdjoint T + S ∘L A.semiAdjoint S) :=
          norm_deformedInner_self_le_semiNumericalRadius hA
            ((hTb.comp hTadjb).add hA (hSb.comp hSadjb)) hx
  have hminus_le : |A.deformedNorm (A.semiAdjoint T x) ^ 2 -
      A.deformedNorm (A.semiAdjoint S x) ^ 2| ≤
      A.deformedOpSeminorm (T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S) := by
    rw [hnorm_T, hnorm_S, (lemma_2_1 hA hsub_sa).1]
    have hre : (⟪x, A ((T ∘L A.semiAdjoint T) x)⟫_ℂ).re -
        (⟪x, A ((S ∘L A.semiAdjoint S) x)⟫_ℂ).re =
        (⟪x, A ((T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S) x)⟫_ℂ).re := by
      simp [sub_apply, map_sub, inner_sub_right]
    rw [hre]
    calc |(⟪x, A ((T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S) x)⟫_ℂ).re|
        ≤ ‖⟪x, A ((T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S) x)⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ A.semiNumericalRadius (T ∘L A.semiAdjoint T - S ∘L A.semiAdjoint S) :=
          norm_deformedInner_self_le_semiNumericalRadius hA
            ((hTb.comp hTadjb).sub hA (hSb.comp hSadjb)) hx
  have hcross_le : ‖⟪A.semiAdjoint T x, A (A.semiAdjoint S x)⟫_ℂ‖ ≤
      A.semiNumericalRadius (S ∘L A.semiAdjoint T) := by
    rw [deformedInner_semiAdjoint_right hA hS (A.semiAdjoint T x) x, norm_inner_symm,
      (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm, ← comp_apply]
    exact norm_deformedInner_self_le_semiNumericalRadius hA (hSb.comp hTadjb) hx
  have hprod_le : 2 * ‖⟪x, A (T x)⟫_ℂ‖ * ‖⟪x, A (S x)⟫_ℂ‖ ≤
      2 * A.semiNumericalRadius T * A.semiNumericalRadius S := by
    have h1 := norm_deformedInner_self_le_semiNumericalRadius hA hTb hx
    have h2 := norm_deformedInner_self_le_semiNumericalRadius hA hSb hx
    nlinarith [norm_nonneg ⟪x, A (T x)⟫_ℂ, norm_nonneg ⟪x, A (S x)⟫_ℂ,
      semiNumericalRadius_nonneg A T, semiNumericalRadius_nonneg A S]
  rw [hT_adj_norm, hS_adj_norm] at htri hprod_le
  dsimp only [R]
  linarith

/-- **Theorem 3.4** (`\label{001}`): Let $T, S \in \mathcal{B}_A(\mathcal{H})$. Then
$$\omega_A(T+S) \le \frac{1}{2}\left[\omega_A(T) + \omega_A(S) +
  \sqrt{(\omega_A(T) - \omega_A(S))^2 + 4\sup_{\theta \in \mathbb{R}}
    \|\Re_A(e^{i\theta}T)\Re_A(e^{i\theta}S)\|_A}\right]
  \le \omega_A(T) + \omega_A(S).$$ -/
theorem theorem_3_4 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T + S) ≤
      (1 / 2 : ℝ) * (A.semiNumericalRadius T + A.semiNumericalRadius S +
        Real.sqrt ((A.semiNumericalRadius T - A.semiNumericalRadius S) ^ 2 +
          4 * ⨆ θ : ℝ, A.deformedOpSeminorm
            (aRealPart A (exp ((θ : ℂ) * I) • T) ∘L aRealPart A (exp ((θ : ℂ) * I) • S)))) ∧
    (1 / 2 : ℝ) * (A.semiNumericalRadius T + A.semiNumericalRadius S +
        Real.sqrt ((A.semiNumericalRadius T - A.semiNumericalRadius S) ^ 2 +
          4 * ⨆ θ : ℝ, A.deformedOpSeminorm
            (aRealPart A (exp ((θ : ℂ) * I) • T) ∘L aRealPart A (exp ((θ : ℂ) * I) • S)))) ≤
      A.semiNumericalRadius T + A.semiNumericalRadius S := by
  have hTb := hT.isSemiBounded hA
  have hSb := hS.isSemiBounded hA
  have hre_op_le (θ : ℝ) :
      A.deformedOpSeminorm (aRealPart A (exp ((θ : ℂ) * I) • T)) ≤ A.semiNumericalRadius T := by
    have hθ_sa := isSemiSelfAdjoint_aRealPart hA (hT.smul (exp ((θ : ℂ) * I)))
    rw [(lemma_2_1 hA hθ_sa).1, aRealPart_def, semiNumericalRadius_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hθb := (hT.smul (exp ((θ : ℂ) * I))).isSemiBounded hA
    have hθadjb :=
      (hasSemiAdjoint_semiAdjoint hA (hT.smul (exp ((θ : ℂ) * I)))).isSemiBounded hA
    calc (1 / 2 : ℝ) * A.semiNumericalRadius
            (exp ((θ : ℂ) * I) • T + A.semiAdjoint (exp ((θ : ℂ) * I) • T))
        ≤ (1 / 2 : ℝ) * (A.semiNumericalRadius (exp ((θ : ℂ) * I) • T) +
            A.semiNumericalRadius (A.semiAdjoint (exp ((θ : ℂ) * I) • T))) := by
          gcongr; exact semiNumericalRadius_add_le hA hθb hθadjb
      _ = A.semiNumericalRadius (exp ((θ : ℂ) * I) • T) := by
          rw [semiNumericalRadius_semiAdjoint hA (hT.smul _)]; ring
      _ = ‖exp ((θ : ℂ) * I)‖ * A.semiNumericalRadius T := semiNumericalRadius_smul _ _ _
      _ = A.semiNumericalRadius T := by rw [norm_exp_ofReal_mul_I, one_mul]
  have hre_op_le_S (θ : ℝ) :
      A.deformedOpSeminorm (aRealPart A (exp ((θ : ℂ) * I) • S)) ≤ A.semiNumericalRadius S := by
    have hθ_sa := isSemiSelfAdjoint_aRealPart hA (hS.smul (exp ((θ : ℂ) * I)))
    rw [(lemma_2_1 hA hθ_sa).1, aRealPart_def, semiNumericalRadius_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hθb := (hS.smul (exp ((θ : ℂ) * I))).isSemiBounded hA
    have hθadjb :=
      (hasSemiAdjoint_semiAdjoint hA (hS.smul (exp ((θ : ℂ) * I)))).isSemiBounded hA
    calc (1 / 2 : ℝ) * A.semiNumericalRadius
            (exp ((θ : ℂ) * I) • S + A.semiAdjoint (exp ((θ : ℂ) * I) • S))
        ≤ (1 / 2 : ℝ) * (A.semiNumericalRadius (exp ((θ : ℂ) * I) • S) +
            A.semiNumericalRadius (A.semiAdjoint (exp ((θ : ℂ) * I) • S))) := by
          gcongr; exact semiNumericalRadius_add_le hA hθb hθadjb
      _ = A.semiNumericalRadius (exp ((θ : ℂ) * I) • S) := by
          rw [semiNumericalRadius_semiAdjoint hA (hS.smul _)]; ring
      _ = ‖exp ((θ : ℂ) * I)‖ * A.semiNumericalRadius S := semiNumericalRadius_smul _ _ _
      _ = A.semiNumericalRadius S := by rw [norm_exp_ofReal_mul_I, one_mul]
  set supTerm : ℝ := ⨆ θ : ℝ, A.deformedOpSeminorm
      (aRealPart A (exp ((θ : ℂ) * I) • T) ∘L aRealPart A (exp ((θ : ℂ) * I) • S))
  have hsup_bdd : BddAbove (Set.range fun θ : ℝ ↦ A.deformedOpSeminorm
      (aRealPart A (exp ((θ : ℂ) * I) • T) ∘L aRealPart A (exp ((θ : ℂ) * I) • S))) := by
    refine ⟨A.semiNumericalRadius T * A.semiNumericalRadius S, ?_⟩
    rintro _ ⟨θ, rfl⟩
    have h1 := (isSemiSelfAdjoint_hasSemiAdjoint hA
      (isSemiSelfAdjoint_aRealPart hA (hT.smul (exp ((θ : ℂ) * I))))).isSemiBounded hA
    have h2 := (isSemiSelfAdjoint_hasSemiAdjoint hA
      (isSemiSelfAdjoint_aRealPart hA (hS.smul (exp ((θ : ℂ) * I))))).isSemiBounded hA
    exact (deformedOpSeminorm_comp_le h1 h2).trans
      (mul_le_mul (hre_op_le θ) (hre_op_le_S θ) (deformedOpSeminorm_nonneg A _)
        (semiNumericalRadius_nonneg A T))
  have hsup_nonneg : 0 ≤ supTerm :=
    Real.iSup_nonneg fun θ ↦ deformedOpSeminorm_nonneg A _
  refine ⟨?_, ?_⟩
  · rw [semiNumericalRadius_eq_iSup_deformedOpSeminorm_aRealPart hA (hT.add hS)]
    refine ciSup_le fun θ ↦ ?_
    let e : ℂ := exp ((θ : ℂ) * I)
    have hre_sa : A.IsSemiSelfAdjoint (aRealPart A (e • (T + S))) :=
      isSemiSelfAdjoint_aRealPart hA ((hT.add hS).smul e)
    rw [(lemma_2_1 hA hre_sa).1, (lemma_2_1 hA hre_sa).2]
    have hre_split : aRealPart A (e • (T + S)) =
        (1 : H →L[ℂ] H) ∘L aRealPart A (e • T) + aRealPart A (e • S) ∘L (1 : H →L[ℂ] H) := by
      rw [← mul_def, ← mul_def, one_mul, mul_one, aRealPart_def, aRealPart_def, aRealPart_def]
      simp only [smul_add]
      rw [semiAdjoint_add (hT.smul e) (hS.smul e)]
      ext x
      simp only [smul_apply, add_apply]
      module
    have hreTb : A.IsSemiBounded (aRealPart A (e • T)) :=
      ((isSemiSelfAdjoint_hasSemiAdjoint hA
        (isSemiSelfAdjoint_aRealPart hA (hT.smul e)))).isSemiBounded hA
    have hreSb : A.IsSemiBounded (aRealPart A (e • S)) :=
      ((isSemiSelfAdjoint_hasSemiAdjoint hA
        (isSemiSelfAdjoint_aRealPart hA (hS.smul e)))).isSemiBounded hA
    have h1_bdd : A.IsSemiBounded (1 : H →L[ℂ] H) :=
      ⟨1, zero_le_one, fun x ↦ by simp [one_apply_eq_self]⟩
    have h1_norm : A.deformedOpSeminorm (1 : H →L[ℂ] H) ≤ 1 :=
      deformedOpSeminorm_le zero_le_one fun x ↦ by simp [one_apply_eq_self]
    rw [hre_split]
    have hlem := lemma_3_3 hA h1_bdd hreSb hreTb h1_bdd
    simp only [← mul_def, mul_one, one_mul] at hlem
    refine hlem.trans ?_
    set a := A.deformedOpSeminorm (aRealPart A (e • T))
    set c := A.deformedOpSeminorm (aRealPart A (e • S))
    set d := A.deformedOpSeminorm (aRealPart A (e • T) ∘L aRealPart A (e • S))
    set A₀ := A.semiNumericalRadius T
    set C₀ := A.semiNumericalRadius S
    have ha : 0 ≤ a := deformedOpSeminorm_nonneg A _
    have hc : 0 ≤ c := deformedOpSeminorm_nonneg A _
    have hd : 0 ≤ d := deformedOpSeminorm_nonneg A _
    have haA : a ≤ A₀ := hre_op_le θ
    have hcC : c ≤ C₀ := hre_op_le_S θ
    have hdD : d * A.deformedOpSeminorm (1 : H →L[ℂ] H) ≤ supTerm := by
      calc d * A.deformedOpSeminorm (1 : H →L[ℂ] H)
          ≤ d * 1 := mul_le_mul_of_nonneg_left h1_norm hd
        _ = d := mul_one d
        _ ≤ supTerm := le_ciSup hsup_bdd θ
    have hmono : a + c + Real.sqrt ((a - c) ^ 2 + 4 * (d * A.deformedOpSeminorm (1 : H →L[ℂ] H))) ≤
        A₀ + C₀ + Real.sqrt ((A₀ - C₀) ^ 2 + 4 * supTerm) := by
      set R₀ := Real.sqrt ((A₀ - C₀) ^ 2 + 4 * supTerm)
      have hR₀ : 0 ≤ R₀ := Real.sqrt_nonneg _
      have hR₀_sq : R₀ ^ 2 = (A₀ - C₀) ^ 2 + 4 * supTerm := Real.sq_sqrt (by positivity)
      have hdiff_le : |a - c| ≤ |A₀ - C₀| + ((A₀ - a) + (C₀ - c)) := by
        rw [abs_le]
        have h1 := neg_abs_le (A₀ - C₀)
        have h2 := le_abs_self (A₀ - C₀)
        constructor <;> linarith
      have habs_R₀ : |A₀ - C₀| ≤ R₀ := by
        rw [← sq_le_sq₀ (abs_nonneg _) hR₀, sq_abs, hR₀_sq]
        nlinarith
      have hsqrt_le : Real.sqrt ((a - c) ^ 2 + 4 * (d * A.deformedOpSeminorm (1 : H →L[ℂ] H))) ≤
          R₀ + ((A₀ - a) + (C₀ - c)) := by
        rw [Real.sqrt_le_left (by linarith)]
        have hsq_diff : (a - c) ^ 2 ≤ (R₀ + ((A₀ - a) + (C₀ - c))) ^ 2 - 4 * supTerm := by
          have h1 : (a - c) ^ 2 ≤ (|A₀ - C₀| + ((A₀ - a) + (C₀ - c))) ^ 2 := by
            rw [← sq_abs (a - c)]
            exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
          have hprod_nonneg : 0 ≤ (R₀ - |A₀ - C₀|) * ((A₀ - a) + (C₀ - c)) :=
            mul_nonneg (sub_nonneg.mpr habs_R₀)
              (add_nonneg (sub_nonneg.mpr haA) (sub_nonneg.mpr hcC))
          have h2 : (|A₀ - C₀| + ((A₀ - a) + (C₀ - c))) ^ 2 ≤
              (R₀ + ((A₀ - a) + (C₀ - c))) ^ 2 - 4 * supTerm := by
            nlinarith [sq_abs (A₀ - C₀)]
          linarith
        linarith
      linarith
    have hmul : (1 / 2 : ℝ) *
          (a + c + Real.sqrt ((a - c) ^ 2 + 4 * (d * A.deformedOpSeminorm (1 : H →L[ℂ] H)))) ≤
        (1 / 2 : ℝ) * (A₀ + C₀ + Real.sqrt ((A₀ - C₀) ^ 2 + 4 * supTerm)) :=
      mul_le_mul_of_nonneg_left hmono (by norm_num)
    simpa only [mul_def, mul_assoc] using hmul
  · have hsup_le : supTerm ≤ A.semiNumericalRadius T * A.semiNumericalRadius S := by
      refine ciSup_le fun θ ↦ ?_
      have h1 := (isSemiSelfAdjoint_hasSemiAdjoint hA
        (isSemiSelfAdjoint_aRealPart hA (hT.smul (exp ((θ : ℂ) * I))))).isSemiBounded hA
      have h2 := (isSemiSelfAdjoint_hasSemiAdjoint hA
        (isSemiSelfAdjoint_aRealPart hA (hS.smul (exp ((θ : ℂ) * I))))).isSemiBounded hA
      exact (deformedOpSeminorm_comp_le h1 h2).trans
        (mul_le_mul (hre_op_le θ) (hre_op_le_S θ) (deformedOpSeminorm_nonneg A _)
          (semiNumericalRadius_nonneg A T))
    have hsqrt_le : Real.sqrt ((A.semiNumericalRadius T - A.semiNumericalRadius S) ^ 2 +
        4 * supTerm) ≤ A.semiNumericalRadius T + A.semiNumericalRadius S := by
      rw [Real.sqrt_le_left
        (add_nonneg (semiNumericalRadius_nonneg A T) (semiNumericalRadius_nonneg A S))]
      nlinarith
    linarith

/-- **Lemma 3.5** (`\label{Lemma:3}`): Let $x, y, e \in \mathcal{H}$ with $\|e\|_A = 1$. Then
$$|\langle x, e \rangle_A \langle e, y \rangle_A| \le
  \frac{1}{2}\big(|\langle x, y \rangle_A| + \|x\|_A \|y\|_A\big).$$ -/
theorem lemma_3_5 {A : H →L[ℂ] H} (hA : 0 ≤ A) {x y e : H} (he : A.deformedNorm e = 1) :
    ‖⟪x, A e⟫_ℂ * ⟪e, A y⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * (‖⟪x, A y⟫_ℂ‖ + A.deformedNorm x * A.deformedNorm y) := by
  have he' : ‖energyEmbedding A e‖ = 1 :=
    (norm_energyEmbedding_eq_deformedNorm hA e).trans he
  have h := buzano_inner_le (x := energyEmbedding A x) (y := energyEmbedding A y) he'
  rwa [inner_energyEmbedding_eq_deformedInner hA, inner_energyEmbedding_eq_deformedInner hA,
    inner_energyEmbedding_eq_deformedInner hA,
    norm_energyEmbedding_eq_deformedNorm hA, norm_energyEmbedding_eq_deformedNorm hA] at h

/-- **Theorem 3.6** (`\label{mai9}` / `\eqref{derive1}`): Let $T, S \in \mathcal{B}_A(\mathcal{H})$.
Then
$$\omega_A(T+S) \le \sqrt{\omega_A^2(T) + \omega_A^2(S) +
  \frac{1}{2}\left\|T^{\sharp_A}T + S S^{\sharp_A}\right\|_A + \omega_A(ST)}.$$ -/
theorem theorem_3_6 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T + S) ≤
      Real.sqrt (A.semiNumericalRadius T ^ 2 + A.semiNumericalRadius S ^ 2 +
        (1 / 2 : ℝ) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) +
        A.semiNumericalRadius (S ∘L T)) := by
  have hTb := hT.isSemiBounded hA
  have hSb := hS.isSemiBounded hA
  have hTadj := hasSemiAdjoint_semiAdjoint hA hT
  have hSadj := hasSemiAdjoint_semiAdjoint hA hS
  have hTadjb := hTadj.isSemiBounded hA
  have hSadjb := hSadj.isSemiBounded hA
  set R : ℝ := A.semiNumericalRadius T ^ 2 + A.semiNumericalRadius S ^ 2 +
      (1 / 2 : ℝ) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) +
      A.semiNumericalRadius (S ∘L T)
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg
      (add_nonneg
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (by norm_num) (deformedOpSeminorm_nonneg A _)))
      (semiNumericalRadius_nonneg A _)
  have hsum_sa : A.IsSemiSelfAdjoint (A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) := by
    rw [isSemiSelfAdjoint_def, comp_add]
    exact (isSemiPositive_semiAdjoint_comp_self hA hT).isSemiSelfAdjoint.add
      (isSemiPositive_self_comp_semiAdjoint hA hS).isSemiSelfAdjoint
  rw [semiNumericalRadius_le_iff hA (hTb.add hA hSb) (Real.sqrt_nonneg R)]
  intro x hx
  rw [Real.le_sqrt (norm_nonneg _) hR]
  have htri := norm_deformedInner_add_sq_le A T S x
  have hS_eq : ‖⟪x, A (S x)⟫_ℂ‖ = ‖⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ := by
    rw [← deformedInner_semiAdjoint_left hA hS, norm_inner_symm,
      (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm]
  have hbuz : 2 * ‖⟪x, A (T x)⟫_ℂ‖ * ‖⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ ≤
      ‖⟪T x, A (A.semiAdjoint S x)⟫_ℂ‖ +
        A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint S x) := by
    have hb := lemma_3_5 hA (x := T x) (y := A.semiAdjoint S x) (e := x) hx
    have hprod : ‖⟪T x, A x⟫_ℂ * ⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ =
        ‖⟪x, A (T x)⟫_ℂ‖ * ‖⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ := by
      rw [norm_mul, norm_inner_symm, (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm]
    rw [hprod] at hb
    linarith
  have hamgm : A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint S x) ≤
      (1 / 2 : ℝ) * (A.deformedNorm (T x) ^ 2 + A.deformedNorm (A.semiAdjoint S x) ^ 2) := by
    nlinarith [sq_nonneg (A.deformedNorm (T x) - A.deformedNorm (A.semiAdjoint S x))]
  have hnorm_sum : A.deformedNorm (T x) ^ 2 + A.deformedNorm (A.semiAdjoint S x) ^ 2 ≤
      A.deformedOpSeminorm (A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) := by
    rw [← re_deformedInner_semiAdjoint_comp_self hA hT x,
      ← re_deformedInner_self_comp_semiAdjoint hA hS x, (lemma_2_1 hA hsum_sa).1]
    have hre : RCLike.re ⟪x, A ((A.semiAdjoint T ∘L T) x)⟫_ℂ +
        RCLike.re ⟪x, A ((S ∘L A.semiAdjoint S) x)⟫_ℂ =
        RCLike.re ⟪x, A ((A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) x)⟫_ℂ := by
      simp [add_apply, map_add, inner_add_right]
    rw [hre]
    calc RCLike.re ⟪x, A ((A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) x)⟫_ℂ
        ≤ ‖⟪x, A ((A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) x)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ A.semiNumericalRadius (A.semiAdjoint T ∘L T + S ∘L A.semiAdjoint S) :=
          norm_deformedInner_self_le_semiNumericalRadius hA
            ((hTadjb.comp hTb).add hA (hSb.comp hSadjb)) hx
  have hST_le : ‖⟪T x, A (A.semiAdjoint S x)⟫_ℂ‖ ≤ A.semiNumericalRadius (S ∘L T) := by
    rw [deformedInner_semiAdjoint_right hA hS (T x) x, norm_inner_symm,
      (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm, ← comp_apply]
    exact norm_deformedInner_self_le_semiNumericalRadius hA (hSb.comp hTb) hx
  have hT_sq : ‖⟪x, A (T x)⟫_ℂ‖ ^ 2 ≤ A.semiNumericalRadius T ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_deformedInner_self_le_semiNumericalRadius hA hTb hx) 2
  have hS_sq : ‖⟪x, A (S x)⟫_ℂ‖ ^ 2 ≤ A.semiNumericalRadius S ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_deformedInner_self_le_semiNumericalRadius hA hSb hx) 2
  rw [hS_eq] at htri hS_sq
  dsimp only [R]
  linarith

private lemma numericalRadius_pow_two_le_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) :
    (T ^ 2).numericalRadius ≤ T.numericalRadius ^ 2 := by
  set w := T.numericalRadius
  have hw : 0 ≤ w := T.numericalRadius_nonneg
  by_cases hw0 : w = 0
  · have hT0 : T = 0 := by
      have h1 : ‖T‖ ≤ 2 * w := T.opNorm_le_two_mul_numericalRadius
      rw [hw0, mul_zero] at h1
      exact norm_le_zero_iff.mp h1
    simp [hT0, hw0]
  have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  rw [numericalRadius_le_iff (sq_nonneg w)]
  intro x hx
  set z : ℂ := ⟪(T ^ 2) x, x⟫_ℂ
  let φ : ℝ := z.arg / 2
  let α : ℂ := exp ((φ : ℂ) * I)
  have hα_norm : ‖α‖ = 1 := norm_exp_ofReal_mul_I φ
  have hα_sq : α ^ 2 = exp (((z.arg : ℝ) : ℂ) * I) := by
    dsimp [α, φ]
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hquad (β : ℂ) (hβ : ‖β‖ = 1) (u : E) : 0 ≤ (⟪(w : ℂ) • u - β • T u, u⟫_ℂ).re := by
    have h1 : (starRingEnd ℂ β * ⟪T u, u⟫_ℂ).re ≤ w * ‖u‖ ^ 2 := by
      calc (starRingEnd ℂ β * ⟪T u, u⟫_ℂ).re
          ≤ ‖starRingEnd ℂ β * ⟪T u, u⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖starRingEnd ℂ β‖ * ‖⟪T u, u⟫_ℂ‖ := norm_mul _ _
        _ = ‖⟪T u, u⟫_ℂ‖ := by rw [RCLike.norm_conj, hβ, one_mul]
        _ = ‖⟪u, T u⟫_ℂ‖ := norm_inner_symm _ _
        _ ≤ w * ‖u‖ ^ 2 := T.norm_inner_apply_self_le_numericalRadius u
    have h2 : (⟪(w : ℂ) • u - β • T u, u⟫_ℂ).re =
        w * ‖u‖ ^ 2 - (starRingEnd ℂ β * ⟪T u, u⟫_ℂ).re := by
      simp only [inner_sub_left, inner_smul_left, Complex.sub_re]
      congr 1
      have hre : (starRingEnd ℂ (w : ℂ) * ⟪u, u⟫_ℂ) = ((w * ‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
        push_cast
        rfl
      rw [hre, Complex.ofReal_re]
    linarith
  let u₁ : E := (w : ℂ) • x + α • T x
  let u₂ : E := (w : ℂ) • x - α • T x
  have hT2 : (T ^ 2) x = T (T x) := rfl
  have hq1 := hquad α hα_norm u₁
  have hu1 : (w : ℂ) • u₁ - α • T u₁ = (w ^ 2 : ℂ) • x - α ^ 2 • (T ^ 2) x := by
    dsimp only [u₁]
    rw [hT2, map_add, map_smul, map_smul, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    module
  have hu2 : (w : ℂ) • u₂ + α • T u₂ = (w ^ 2 : ℂ) • x - α ^ 2 • (T ^ 2) x := by
    dsimp only [u₂]
    rw [hT2, map_sub, map_smul, map_smul, smul_sub, smul_sub, smul_smul, smul_smul,
      smul_smul, smul_smul]
    module
  have hq2' : 0 ≤ (⟪(w : ℂ) • u₂ + α • T u₂, u₂⟫_ℂ).re := by
    have h := hquad (-α) (by simpa using hα_norm) u₂
    rwa [neg_smul, sub_neg_eq_add] at h
  rw [hu1] at hq1
  rw [hu2] at hq2'
  have hsum_u : u₁ + u₂ = ((2 * w : ℝ) : ℂ) • x := by
    simp only [u₁, u₂, Complex.ofReal_mul, Complex.ofReal_ofNat]
    module
  have hcomb : 0 ≤ 2 * w * (w ^ 2 - (starRingEnd ℂ (α ^ 2) * z).re) := by
    have hadd : 0 ≤ (⟪(w ^ 2 : ℂ) • x - α ^ 2 • (T ^ 2) x, u₁ + u₂⟫_ℂ).re := by
      rw [inner_add_right, Complex.add_re]
      linarith
    rw [hsum_u] at hadd
    have hre_eq : (⟪(w ^ 2 : ℂ) • x - α ^ 2 • (T ^ 2) x, ((2 * w : ℝ) : ℂ) • x⟫_ℂ).re =
        2 * w * (w ^ 2 - (starRingEnd ℂ (α ^ 2) * z).re) := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one,
        ← Complex.ofReal_pow, Complex.conj_ofReal]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      dsimp only [z]
      ring
    rwa [hre_eq] at hadd
  have hrot : starRingEnd ℂ (α ^ 2) * z = (‖z‖ : ℂ) := by
    have habs := Complex.norm_mul_exp_arg_mul_I z
    rw [hα_sq, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    calc exp (-(((z.arg : ℝ) : ℂ) * I)) * z
        = exp (-(((z.arg : ℝ) : ℂ) * I)) * ((‖z‖ : ℂ) * exp ((z.arg : ℂ) * I)) := by rw [habs]
      _ = (‖z‖ : ℂ) * (exp (-(((z.arg : ℝ) : ℂ) * I)) * exp ((z.arg : ℂ) * I)) := by ring
      _ = (‖z‖ : ℂ) * exp (-(((z.arg : ℝ) : ℂ) * I) + ((z.arg : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
      _ = (‖z‖ : ℂ) := by simp
  rw [hrot, Complex.ofReal_re] at hcomb
  have hdiv : 0 ≤ w ^ 2 - ‖z‖ := nonneg_of_mul_nonneg_right hcomb (by positivity)
  have hz_norm : ‖⟪x, (T ^ 2) x⟫_ℂ‖ = ‖z‖ := norm_inner_symm _ _
  linarith

/-- **Corollary 3.7** (`\label{corr2020}`): Let $T \in \mathcal{B}_A(\mathcal{H})$. Then
$$\omega_A(T) \le \frac{1}{2}\sqrt{{\big\|TT^{\sharp_A} + T^{\sharp_A} T\big\|}_A +
  2\omega_A(T^2)} \le \frac{\sqrt{2}}{2}\sqrt{\|T^{\sharp_A} T+TT^{\sharp_A}\|_A}.$$ -/
theorem corollary_3_7 {A T : H →L[ℂ] H} (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) :
    A.semiNumericalRadius T ≤
      (1 / 2 : ℝ) * Real.sqrt (A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
        2 * A.semiNumericalRadius (T ^ 2)) ∧
    (1 / 2 : ℝ) * Real.sqrt (A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
        2 * A.semiNumericalRadius (T ^ 2)) ≤
      (Real.sqrt 2 / 2) *
        Real.sqrt (A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)) := by
  have hTb := hT.isSemiBounded hA
  have h2wT_nonneg : 0 ≤ 2 * A.semiNumericalRadius T :=
    mul_nonneg (by norm_num) (semiNumericalRadius_nonneg A T)
  have h2T : T + T = (2 : ℂ) • T := by
    ext x; simp [two_smul]
  have hcomm : T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T =
      A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T := add_comm _ _
  have hT_sq_eq : T ∘L T = T ^ 2 := by rw [sq, mul_def]
  have hfirst : A.semiNumericalRadius T ≤
      (1 / 2 : ℝ) * Real.sqrt (A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
        2 * A.semiNumericalRadius (T ^ 2)) := by
    have h36 := theorem_3_6 hA hT hT
    rw [h2T, semiNumericalRadius_smul, hT_sq_eq, ← hcomm] at h36
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2norm] at h36
    set X := A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
      2 * A.semiNumericalRadius (T ^ 2)
    have hX : 0 ≤ X := add_nonneg (deformedOpSeminorm_nonneg A _)
      (mul_nonneg (by norm_num) (semiNumericalRadius_nonneg A _))
    have hR36_nonneg : 0 ≤ A.semiNumericalRadius T ^ 2 + A.semiNumericalRadius T ^ 2 +
        (1 / 2 : ℝ) * A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
        A.semiNumericalRadius (T ^ 2) :=
      add_nonneg
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (by norm_num) (deformedOpSeminorm_nonneg A _)))
        (semiNumericalRadius_nonneg A _)
    have hsq : (2 * A.semiNumericalRadius T) ^ 2 ≤ X := by
      have hsq2 : (2 * A.semiNumericalRadius T) ^ 2 ≤
          A.semiNumericalRadius T ^ 2 + A.semiNumericalRadius T ^ 2 +
          (1 / 2 : ℝ) *
            A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
          A.semiNumericalRadius (T ^ 2) := by
        rw [Real.le_sqrt h2wT_nonneg hR36_nonneg] at h36
        exact h36
      dsimp [X]
      linarith
    have hsqrt : 2 * A.semiNumericalRadius T ≤ Real.sqrt X :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  have hpow2 : A.semiNumericalRadius (T ^ 2) ≤ A.semiNumericalRadius T ^ 2 := by
    rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA (T ^ 2) (hTb.pow 2),
      semiNumericalRadius_eq_numericalRadius_semiInduced hA T hTb,
      semiInduced_pow hA hTb 2 (hTb.pow 2)]
    exact numericalRadius_pow_two_le_self (A.semiInduced hA T hTb)
  have hhalf_sq : A.semiNumericalRadius T ^ 2 ≤
      (1 / 2 : ℝ) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) := by
    have hsq1 : (2 * A.semiNumericalRadius T) ^ 2 ≤
        A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
        2 * A.semiNumericalRadius (T ^ 2) := by
      have h1 := hfirst
      have hX0 : 0 ≤ A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
          2 * A.semiNumericalRadius (T ^ 2) :=
        add_nonneg (deformedOpSeminorm_nonneg A _)
          (mul_nonneg (by norm_num) (semiNumericalRadius_nonneg A _))
      have h2 : 2 * A.semiNumericalRadius T ≤
          Real.sqrt (A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
            2 * A.semiNumericalRadius (T ^ 2)) := by linarith
      rw [Real.le_sqrt h2wT_nonneg hX0] at h2
      exact h2
    rw [hcomm] at hsq1
    linarith
  refine ⟨hfirst, ?_⟩
  set N := A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)
  have hN : 0 ≤ N := deformedOpSeminorm_nonneg A _
  have hinner_le : A.deformedOpSeminorm (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) +
      2 * A.semiNumericalRadius (T ^ 2) ≤ 2 * N := by
    rw [hcomm]
    dsimp [N] at hhalf_sq ⊢
    linarith
  calc (1 / 2 : ℝ) * Real.sqrt (A.deformedOpSeminorm
          (T ∘L A.semiAdjoint T + A.semiAdjoint T ∘L T) + 2 * A.semiNumericalRadius (T ^ 2))
      ≤ (1 / 2 : ℝ) * Real.sqrt (2 * N) := by gcongr
    _ = (Real.sqrt 2 / 2) * Real.sqrt N := by
        rw [Real.sqrt_mul zero_le_two N]; ring

/-- **Theorem 3.9** (`\label{th-norm}`): Let $T, S \in \mathcal{B}_A(\mathcal{H})$ be
$A$-selfadjoint. Then
$$\omega_A(T+S) \le \sqrt{\omega_A^2(T + iS) + \omega_A(ST) + \|T\|_A \|S\|_A}
  \le \omega_A(T) + \omega_A(S).$$ -/
theorem theorem_3_9 {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiSelfAdjoint T) (hS : A.IsSemiSelfAdjoint S) :
    A.semiNumericalRadius (T + S) ≤
      Real.sqrt (A.semiNumericalRadius (T + I • S) ^ 2 +
        A.semiNumericalRadius (S ∘L T) +
        A.deformedOpSeminorm T * A.deformedOpSeminorm S) ∧
    Real.sqrt (A.semiNumericalRadius (T + I • S) ^ 2 +
        A.semiNumericalRadius (S ∘L T) +
        A.deformedOpSeminorm T * A.deformedOpSeminorm S) ≤
      A.semiNumericalRadius T + A.semiNumericalRadius S := by
  have hTadj := isSemiSelfAdjoint_hasSemiAdjoint hA hT
  have hSadj := isSemiSelfAdjoint_hasSemiAdjoint hA hS
  have hTb := hTadj.isSemiBounded hA
  have hSb := hSadj.isSemiBounded hA
  have hTim (x : H) : (⟪x, A (T x)⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪x, A (T x)⟫_ℂ = ⟪x, A (T x)⟫_ℂ := by
      rw [inner_conj_symm, ← comp_apply, hT.isSymmetric.apply_clm]
    exact Complex.conj_eq_iff_im.mp hconj
  have hSim (x : H) : (⟪x, A (S x)⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪x, A (S x)⟫_ℂ = ⟪x, A (S x)⟫_ℂ := by
      rw [inner_conj_symm, ← comp_apply, hS.isSymmetric.apply_clm]
    exact Complex.conj_eq_iff_im.mp hconj
  set R : ℝ := A.semiNumericalRadius (T + I • S) ^ 2 +
      A.semiNumericalRadius (S ∘L T) +
      A.deformedOpSeminorm T * A.deformedOpSeminorm S
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (add_nonneg (sq_nonneg _) (semiNumericalRadius_nonneg A _))
      (mul_nonneg (deformedOpSeminorm_nonneg A T) (deformedOpSeminorm_nonneg A S))
  refine ⟨?_, ?_⟩
  · rw [semiNumericalRadius_le_iff hA (hTb.add hA hSb) (Real.sqrt_nonneg R)]
    intro x hx
    rw [Real.le_sqrt (norm_nonneg _) hR]
    have htri := norm_deformedInner_add_sq_le A T S x
    have hpyth : ‖⟪x, A (T x)⟫_ℂ‖ ^ 2 + ‖⟪x, A (S x)⟫_ℂ‖ ^ 2 =
        ‖⟪x, A ((T + I • S) x)⟫_ℂ‖ ^ 2 := by
      have h1 : ‖⟪x, A (T x)⟫_ℂ‖ ^ 2 = (⟪x, A (T x)⟫_ℂ).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hTim x]; ring
      have h2 : ‖⟪x, A (S x)⟫_ℂ‖ ^ 2 = (⟪x, A (S x)⟫_ℂ).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hSim x]; ring
      have h3 : ‖⟪x, A ((T + I • S) x)⟫_ℂ‖ ^ 2 =
          (⟪x, A (T x)⟫_ℂ).re ^ 2 + (⟪x, A (S x)⟫_ℂ).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [add_apply, smul_apply, map_add, map_smul, inner_add_right, inner_smul_right,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, hTim x, hSim x]
        ring
      linarith
    have hS_eq : ‖⟪x, A (S x)⟫_ℂ‖ = ‖⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ := by
      rw [← deformedInner_semiAdjoint_left hA hSadj, norm_inner_symm,
        (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm]
    have hbuz : 2 * ‖⟪x, A (T x)⟫_ℂ‖ * ‖⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ ≤
        ‖⟪T x, A (A.semiAdjoint S x)⟫_ℂ‖ +
          A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint S x) := by
      have hb := lemma_3_5 hA (x := T x) (y := A.semiAdjoint S x) (e := x) hx
      have hprod : ‖⟪T x, A x⟫_ℂ * ⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ =
          ‖⟪x, A (T x)⟫_ℂ‖ * ‖⟪x, A (A.semiAdjoint S x)⟫_ℂ‖ := by
        rw [norm_mul, norm_inner_symm, (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm]
      rw [hprod] at hb
      linarith
    have hST_le : ‖⟪T x, A (A.semiAdjoint S x)⟫_ℂ‖ ≤ A.semiNumericalRadius (S ∘L T) := by
      rw [deformedInner_semiAdjoint_right hA hSadj (T x) x, norm_inner_symm,
        (nonneg_iff_isPositive.mp hA).isSymmetric.apply_clm, ← comp_apply]
      exact norm_deformedInner_self_le_semiNumericalRadius hA (hSb.comp hTb) hx
    have hnorm_prod : A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint S x) ≤
        A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
      have h1 : A.deformedNorm (T x) ≤ A.deformedOpSeminorm T := by
        simpa [hx] using deformedNorm_apply_le hTb x
      have h2 : A.deformedNorm (A.semiAdjoint S x) ≤ A.deformedOpSeminorm S := by
        have h := deformedNorm_apply_le ((hasSemiAdjoint_semiAdjoint hA hSadj).isSemiBounded hA) x
        rwa [deformedOpSeminorm_semiAdjoint hA hSadj, hx, mul_one] at h
      exact mul_le_mul h1 h2 (deformedNorm_nonneg _ _) (deformedOpSeminorm_nonneg A T)
    have hTiS_le : ‖⟪x, A ((T + I • S) x)⟫_ℂ‖ ^ 2 ≤
        A.semiNumericalRadius (T + I • S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_deformedInner_self_le_semiNumericalRadius hA (hTb.add hA (hSb.smul I)) hx) 2
    rw [hS_eq] at htri hpyth
    linarith
  · have hTiS_bound : A.semiNumericalRadius (T + I • S) ^ 2 ≤
        A.deformedOpSeminorm T ^ 2 + A.deformedOpSeminorm S ^ 2 := by
      have h1 : A.semiNumericalRadius (T + I • S) ≤
          Real.sqrt (A.deformedOpSeminorm T ^ 2 + A.deformedOpSeminorm S ^ 2) := by
        rw [semiNumericalRadius_le_iff hA (hTb.add hA (hSb.smul I)) (Real.sqrt_nonneg _)]
        intro x hx
        rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
        have h3 : ‖⟪x, A ((T + I • S) x)⟫_ℂ‖ ^ 2 =
            (⟪x, A (T x)⟫_ℂ).re ^ 2 + (⟪x, A (S x)⟫_ℂ).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [add_apply, smul_apply, map_add, map_smul, inner_add_right, inner_smul_right,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, hTim x, hSim x]
          ring
        have hT_le : (⟪x, A (T x)⟫_ℂ).re ^ 2 ≤ A.deformedOpSeminorm T ^ 2 := by
          have h := (Complex.abs_re_le_norm ⟪x, A (T x)⟫_ℂ).trans
            ((norm_deformedInner_self_le_semiNumericalRadius hA hTb hx).trans
              (semiNumericalRadius_le_deformedOpSeminorm hA hTb))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        have hS_le : (⟪x, A (S x)⟫_ℂ).re ^ 2 ≤ A.deformedOpSeminorm S ^ 2 := by
          have h := (Complex.abs_re_le_norm ⟪x, A (S x)⟫_ℂ).trans
            ((norm_deformedInner_self_le_semiNumericalRadius hA hSb hx).trans
              (semiNumericalRadius_le_deformedOpSeminorm hA hSb))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        linarith
      calc A.semiNumericalRadius (T + I • S) ^ 2
          ≤ Real.sqrt (A.deformedOpSeminorm T ^ 2 + A.deformedOpSeminorm S ^ 2) ^ 2 :=
            pow_le_pow_left₀ (semiNumericalRadius_nonneg A _) h1 2
        _ = A.deformedOpSeminorm T ^ 2 + A.deformedOpSeminorm S ^ 2 :=
            Real.sq_sqrt (by positivity)
    have hST_bound : A.semiNumericalRadius (S ∘L T) ≤
        A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
      calc A.semiNumericalRadius (S ∘L T)
          ≤ A.deformedOpSeminorm (S ∘L T) :=
            semiNumericalRadius_le_deformedOpSeminorm hA (hSb.comp hTb)
        _ ≤ A.deformedOpSeminorm S * A.deformedOpSeminorm T := deformedOpSeminorm_comp_le hSb hTb
        _ = A.deformedOpSeminorm T * A.deformedOpSeminorm S := mul_comm _ _
    dsimp [R]
    rw [Real.sqrt_le_left
      (add_nonneg (semiNumericalRadius_nonneg A T) (semiNumericalRadius_nonneg A S)),
      ← hT.semiNumericalRadius_eq_deformedOpSeminorm hA hTb,
      ← hS.semiNumericalRadius_eq_deformedOpSeminorm hA hSb] at *
    nlinarith [semiNumericalRadius_nonneg A T, semiNumericalRadius_nonneg A S]

private lemma semiInduced_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {A : H →L[ℂ] H}
    (hA : 0 ≤ A) (S : ι → (H →L[ℂ] H)) (hS : ∀ i ∈ s, A.IsSemiBounded (S i))
    (hsum : A.IsSemiBounded (∑ i ∈ s, S i)) :
    A.semiInduced hA (∑ i ∈ s, S i) hsum =
      ∑ i ∈ s, if hi : i ∈ s then A.semiInduced hA (S i) (hS i hi) else 0 := by
  refine (eq_semiInduced_of_comp hA hsum ?_).symm
  ext x : 2
  simp only [comp_apply, sum_apply, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  split_ifs; rw [semiInduced_energyEmbedding]

private lemma modulus_semiInduced_pow {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (m : ℕ) :
    (A.semiInduced hA T (hT.isSemiBounded hA)).modulus ^ (2 * m) =
      A.semiInduced hA ((A.semiAdjoint T ∘L T) ^ m)
        (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).pow m |>.isSemiBounded hA) := by
  let L : EnergySpace A →L[ℂ] EnergySpace A := A.semiInduced hA T (hT.isSemiBounded hA)
  have hmod2 : L.modulus ^ 2 =
      A.semiInduced hA (A.semiAdjoint T ∘L T)
        (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA) := by
    calc L.modulus ^ 2
        = L† * L := ((eq_modulus_iff (T := L)).1 rfl).2
      _ = A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA) := by
          rw [mul_def, adjoint_semiInduced hA hT,
            semiInduced_comp hA ((hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA)
              (hT.isSemiBounded hA)
              (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)]
  rw [pow_mul, hmod2, ← semiInduced_pow hA
    (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA) m
    ((((hasSemiAdjoint_semiAdjoint hA hT).comp hT).pow m).isSemiBounded hA)]

private lemma semiInduced_eq_of_comp_left {A X₁ X₂ : H →L[ℂ] H} (hA : 0 ≤ A)
    (h₁ : A.IsSemiBounded X₁) (h₂ : A.IsSemiBounded X₂) (hcomp : A ∘L X₁ = A ∘L X₂) :
    A.semiInduced hA X₁ h₁ = A.semiInduced hA X₂ h₂ := by
  refine (eq_semiInduced_of_comp hA h₁ ?_).symm
  ext x
  simp only [comp_apply, semiInduced_energyEmbedding]
  rw [← sub_eq_zero, ← norm_eq_zero, ← Submodule.coe_sub, ← map_sub]
  change ‖A.energyEmbedding (X₂ x - X₁ x)‖ = 0
  rw [norm_energyEmbedding_eq_deformedNorm hA, deformedNorm_eq_zero_iff hA, map_sub,
    ← comp_apply, ← comp_apply, hcomp, sub_self]

private lemma modulus_adjoint_semiInduced_pow {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (m : ℕ) :
    ((A.semiInduced hA T (hT.isSemiBounded hA))†).modulus ^ (2 * m) =
      A.semiInduced hA ((T ∘L A.semiAdjoint T) ^ m)
        ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).pow m |>.isSemiBounded hA) := by
  have hTadj := hasSemiAdjoint_semiAdjoint hA hT
  have hTadj2 := hasSemiAdjoint_semiAdjoint hA hTadj
  have h1 := modulus_semiInduced_pow hA hTadj m
  have hadj : A ∘L A.semiAdjoint (A.semiAdjoint T) = A ∘L T := by
    calc A ∘L A.semiAdjoint (A.semiAdjoint T)
        = (A.semiAdjoint T)† ∘L A := comp_semiAdjoint hTadj
      _ = (A.semiAdjoint T)† ∘L A† := by
            rw [(nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq]
      _ = (A ∘L A.semiAdjoint T)† := (adjoint_comp _ _).symm
      _ = (T† ∘L A)† := by rw [comp_semiAdjoint hT]
      _ = A† ∘L T†† := adjoint_comp _ _
      _ = A ∘L T := by
            rw [(nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq, adjoint_adjoint]
  have h0 : A.semiInduced hA (A.semiAdjoint (A.semiAdjoint T)) (hTadj2.isSemiBounded hA) =
      A.semiInduced hA T (hT.isSemiBounded hA) :=
    semiInduced_eq_of_comp_left hA _ _ hadj
  have hL : (A.semiInduced hA T (hT.isSemiBounded hA))† =
      A.semiInduced hA (A.semiAdjoint T) (hTadj.isSemiBounded hA) :=
    adjoint_semiInduced hA hT
  have hL_pow := congr_arg (fun f ↦ f.modulus ^ (2 * m)) hL
  rw [hL_pow, h1,
    semiInduced_pow hA ((hTadj2.comp hTadj).isSemiBounded hA) m
      (((hTadj2.comp hTadj).pow m).isSemiBounded hA),
    semiInduced_comp hA (hTadj2.isSemiBounded hA) (hTadj.isSemiBounded hA)
      ((hTadj2.comp hTadj).isSemiBounded hA),
    h0,
    ← semiInduced_comp hA (hT.isSemiBounded hA) (hTadj.isSemiBounded hA)
      ((hT.comp hTadj).isSemiBounded hA),
    ← semiInduced_pow hA ((hT.comp hTadj).isSemiBounded hA) m
      (((hT.comp hTadj).pow m).isSemiBounded hA)]

private lemma hasSemiAdjoint_finset_sum {ι : Type*} (s : Finset ι) {A : H →L[ℂ] H}
    (S : ι → (H →L[ℂ] H)) (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i)) :
    A.HasSemiAdjoint (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasSemiAdjoint.zero A
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hS a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace H] in
private lemma isSemiBounded_finset_sum {ι : Type*} (s : Finset ι) {A : H →L[ℂ] H} (hA : 0 ≤ A)
    (S : ι → (H →L[ℂ] H)) (hS : ∀ i ∈ s, A.IsSemiBounded (S i)) :
    A.IsSemiBounded (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0, le_rfl, fun x ↦ by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hS a (Finset.mem_insert_self a s)).add hA
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private noncomputable def semiInducedFinset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A : H →L[ℂ] H} (hA : 0 ≤ A) (S : ι → (H →L[ℂ] H))
    (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i)) (i : ι) :
    EnergySpace A →L[ℂ] EnergySpace A :=
  if hi : i ∈ s then A.semiInduced hA (S i) ((hS i hi).isSemiBounded hA) else 0

private lemma semiNumericalRadius_finset_sum_eq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A : H →L[ℂ] H} (hA : 0 ≤ A) (S : ι → (H →L[ℂ] H))
    (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i)) :
    A.semiNumericalRadius (∑ i ∈ s, S i) =
      (∑ i ∈ s, semiInducedFinset s hA S hS i).numericalRadius := by
  have hSb : ∀ i ∈ s, A.IsSemiBounded (S i) := fun i hi ↦ (hS i hi).isSemiBounded hA
  have hsum_bdd : A.IsSemiBounded (∑ i ∈ s, S i) := isSemiBounded_finset_sum s hA S hSb
  rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA _ hsum_bdd,
    semiInduced_sum s hA S hSb hsum_bdd]
  rfl

private lemma semiInducedFinset_modulus_pow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A : H →L[ℂ] H} (hA : 0 ≤ A) (S : ι → (H →L[ℂ] H))
    (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i)) {i : ι} (hi : i ∈ s) (m : ℕ) :
    (semiInducedFinset s hA S hS i).modulus ^ (2 * m) =
      A.semiInduced hA ((A.semiAdjoint (S i) ∘L S i) ^ m)
        (((hasSemiAdjoint_semiAdjoint hA (hS i hi)).comp (hS i hi)).pow m |>.isSemiBounded hA) := by
  simp only [semiInducedFinset, dite_eq_left hi]
  exact modulus_semiInduced_pow hA (hS i hi) m

private lemma semiInducedFinset_adjoint_modulus_pow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A : H →L[ℂ] H} (hA : 0 ≤ A) (S : ι → (H →L[ℂ] H))
    (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i)) {i : ι} (hi : i ∈ s) (m : ℕ) :
    ((semiInducedFinset s hA S hS i)†).modulus ^ (2 * m) =
      A.semiInduced hA ((S i ∘L A.semiAdjoint (S i)) ^ m)
        (((hS i hi).comp (hasSemiAdjoint_semiAdjoint hA (hS i hi))).pow m |>.isSemiBounded hA) := by
  simp only [semiInducedFinset, dite_eq_left hi]
  exact modulus_adjoint_semiInduced_pow hA (hS i hi) m

/-- **Theorem 3.10** (`\label{theo1}`): For $S_i \in \mathcal{B}_A(\mathcal{H})$ ($i \in s$) and
$n \ge 1$,
$$\omega_A^{4n}\left(\sum_{i \in s} S_i\right) \le \frac{(\#s)^{4n-1}}{4}\left[
  \left\|\sum_{i \in s} \Big((S_i^{\sharp_A} S_i)^{2n} + (S_i S_i^{\sharp_A})^{2n}\Big)\right\|_A
  + 2 \sum_{i \in s} \omega_A\Big((S_i^{\sharp_A} S_i)^n (S_i S_i^{\sharp_A})^n\Big)\right].$$ -/
theorem theorem_3_10 {ι : Type*} (s : Finset ι) {A : H →L[ℂ] H} (hA : 0 ≤ A)
    (S : ι → (H →L[ℂ] H)) (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i))
    {n : ℕ} (hn : 1 ≤ n) :
    A.semiNumericalRadius (∑ i ∈ s, S i) ^ (4 * n) ≤
      ((s.card : ℝ) ^ (4 * n - 1) / 4) *
        (A.deformedOpSeminorm (∑ i ∈ s,
            ((A.semiAdjoint (S i) ∘L S i) ^ (2 * n) + (S i ∘L A.semiAdjoint (S i)) ^ (2 * n))) +
          2 * ∑ i ∈ s, A.semiNumericalRadius
            (((A.semiAdjoint (S i) ∘L S i) ^ n) ∘L ((S i ∘L A.semiAdjoint (S i)) ^ n))) := by
  classical
  let L := semiInducedFinset s hA S hS
  have hcl := classical_sum_pow_four_le s L hn
  rw [← semiNumericalRadius_finset_sum_eq s hA S hS] at hcl
  have h_norm_eq :
      ‖∑ i ∈ s, ((L i).modulus ^ (4 * n) + ((L i)†).modulus ^ (4 * n))‖ =
        A.deformedOpSeminorm (∑ i ∈ s,
          ((A.semiAdjoint (S i) ∘L S i) ^ (2 * n) + (S i ∘L A.semiAdjoint (S i)) ^ (2 * n))) := by
    have hterm_bdd : ∀ i ∈ s, A.IsSemiBounded
        ((A.semiAdjoint (S i) ∘L S i) ^ (2 * n) + (S i ∘L A.semiAdjoint (S i)) ^ (2 * n)) := by
      intro i hi
      exact (((hasSemiAdjoint_semiAdjoint hA (hS i hi)).comp (hS i hi)).pow (2 * n)
        |>.isSemiBounded hA).add hA
        (((hS i hi).comp (hasSemiAdjoint_semiAdjoint hA (hS i hi))).pow (2 * n)
          |>.isSemiBounded hA)
    have hsum_bdd2 := isSemiBounded_finset_sum s hA _ hterm_bdd
    rw [← norm_semiInduced hA _ hsum_bdd2, semiInduced_sum s hA _ hterm_bdd hsum_bdd2]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left hi, semiInduced_add hA _ _ (hterm_bdd i hi), show 4 * n = 2 * (2 * n) by ring,
      semiInducedFinset_modulus_pow s hA S hS hi (2 * n),
      semiInducedFinset_adjoint_modulus_pow s hA S hS hi (2 * n)]
  have h_sum_nr :
      ∑ i ∈ s, (((L i).modulus ^ (2 * n)) ∘L (((L i)†).modulus ^ (2 * n))).numericalRadius =
        ∑ i ∈ s, A.semiNumericalRadius
          (((A.semiAdjoint (S i) ∘L S i) ^ n) ∘L ((S i ∘L A.semiAdjoint (S i)) ^ n)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 := ((hasSemiAdjoint_semiAdjoint hA (hS i hi)).comp (hS i hi)).pow n |>.isSemiBounded hA
    have h2 := ((hS i hi).comp (hasSemiAdjoint_semiAdjoint hA (hS i hi))).pow n |>.isSemiBounded hA
    rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA _ (h1.comp h2),
      semiInduced_comp hA h1 h2 (h1.comp h2),
      semiInducedFinset_modulus_pow s hA S hS hi n,
      semiInducedFinset_adjoint_modulus_pow s hA S hS hi n]
  rw [h_norm_eq, h_sum_nr] at hcl
  linarith

/-- **Corollary 3.11** (`main.tex:844-849`): Taking $k = 1$ and $n = 1$ in Theorem 3.10 yields
$$\omega_A^4(S) \le \frac{1}{4}\left\|(S^{\sharp_A}S)^2 + (S S^{\sharp_A})^2\right\|_A +
  \frac{1}{2}\omega_A(S^{\sharp_A} S^2 S^{\sharp_A}).$$ -/
theorem corollary_3_11 {A S : H →L[ℂ] H} (hA : 0 ≤ A) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius S ^ 4 ≤
      (1 / 4 : ℝ) *
        A.deformedOpSeminorm ((A.semiAdjoint S ∘L S) ^ 2 + (S ∘L A.semiAdjoint S) ^ 2) +
      (1 / 2 : ℝ) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L (S ^ 2) ∘L A.semiAdjoint S) := by
  have h := theorem_3_10 ({()} : Finset Unit) hA (fun _ ↦ S) (fun _ _ ↦ hS) (n := 1) le_rfl
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_pow, one_div,
    pow_one] at h
  have hprod : (A.semiAdjoint S ∘L S) ∘L (S ∘L A.semiAdjoint S) =
      A.semiAdjoint S ∘L (S ^ 2) ∘L A.semiAdjoint S := by
    rw [sq, mul_def]
    simp only [comp_assoc]
  rw [hprod] at h
  linarith

/-- **Theorem 3.12** (`\label{theo2}`): For $S_i \in \mathcal{B}_A(\mathcal{H})$ ($i \in s$) and
$n \ge 1$,
$$\omega_A^{2n}\left(\sum_{i \in s} S_i\right) \le \frac{(\#s)^{2n-1}}{2}\left\|
  \sum_{i \in s} \Big((S_i^{\sharp_A} S_i)^n + (S_i S_i^{\sharp_A})^n\Big)\right\|_A.$$ -/
theorem theorem_3_12 {ι : Type*} (s : Finset ι) {A : H →L[ℂ] H} (hA : 0 ≤ A)
    (S : ι → (H →L[ℂ] H)) (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i))
    {n : ℕ} (hn : 1 ≤ n) :
    A.semiNumericalRadius (∑ i ∈ s, S i) ^ (2 * n) ≤
      ((s.card : ℝ) ^ (2 * n - 1) / 2) *
        A.deformedOpSeminorm (∑ i ∈ s,
          ((A.semiAdjoint (S i) ∘L S i) ^ n + (S i ∘L A.semiAdjoint (S i)) ^ n)) := by
  classical
  let L := semiInducedFinset s hA S hS
  have hcl := classical_sum_pow_two_le s L hn
  rw [← semiNumericalRadius_finset_sum_eq s hA S hS] at hcl
  have h_norm_eq :
      ‖∑ i ∈ s, ((L i).modulus ^ (2 * n) + ((L i)†).modulus ^ (2 * n))‖ =
        A.deformedOpSeminorm (∑ i ∈ s,
          ((A.semiAdjoint (S i) ∘L S i) ^ n + (S i ∘L A.semiAdjoint (S i)) ^ n)) := by
    have hterm_bdd : ∀ i ∈ s, A.IsSemiBounded
        ((A.semiAdjoint (S i) ∘L S i) ^ n + (S i ∘L A.semiAdjoint (S i)) ^ n) := by
      intro i hi
      exact (((hasSemiAdjoint_semiAdjoint hA (hS i hi)).comp (hS i hi)).pow n
        |>.isSemiBounded hA).add hA
        (((hS i hi).comp (hasSemiAdjoint_semiAdjoint hA (hS i hi))).pow n
          |>.isSemiBounded hA)
    have hsum_bdd2 := isSemiBounded_finset_sum s hA _ hterm_bdd
    rw [← norm_semiInduced hA _ hsum_bdd2, semiInduced_sum s hA _ hterm_bdd hsum_bdd2]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left hi, semiInduced_add hA _ _ (hterm_bdd i hi),
      semiInducedFinset_modulus_pow s hA S hS hi n,
      semiInducedFinset_adjoint_modulus_pow s hA S hS hi n]
  rwa [h_norm_eq] at hcl

/-- **Theorem 3.13** (`\label{theo3}`): For $S_i \in \mathcal{B}_A(\mathcal{H})$ ($i \in s$) and
$n \ge 1$,
$$\omega_A^{2n}\left(\sum_{i \in s} S_i\right) \le \frac{(\#s)^{2n-1}}{\sqrt{2}} \sum_{i \in s}
  \omega_A\Big((S_i^{\sharp_A} S_i)^n + i (S_i S_i^{\sharp_A})^n\Big).$$ -/
theorem theorem_3_13 {ι : Type*} (s : Finset ι) {A : H →L[ℂ] H} (hA : 0 ≤ A)
    (S : ι → (H →L[ℂ] H)) (hS : ∀ i ∈ s, A.HasSemiAdjoint (S i))
    {n : ℕ} (hn : 1 ≤ n) :
    A.semiNumericalRadius (∑ i ∈ s, S i) ^ (2 * n) ≤
      ((s.card : ℝ) ^ (2 * n - 1) / Real.sqrt 2) *
        ∑ i ∈ s, A.semiNumericalRadius
          ((A.semiAdjoint (S i) ∘L S i) ^ n + I • (S i ∘L A.semiAdjoint (S i)) ^ n) := by
  classical
  let L := semiInducedFinset s hA S hS
  have hcl := classical_sum_pow_two_complex_le s L hn
  rw [← semiNumericalRadius_finset_sum_eq s hA S hS] at hcl
  have h_sum_nr :
      ∑ i ∈ s, ((L i).modulus ^ (2 * n) + I • ((L i)†).modulus ^ (2 * n)).numericalRadius =
        ∑ i ∈ s, A.semiNumericalRadius
          ((A.semiAdjoint (S i) ∘L S i) ^ n + I • (S i ∘L A.semiAdjoint (S i)) ^ n) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 := ((hasSemiAdjoint_semiAdjoint hA (hS i hi)).comp (hS i hi)).pow n |>.isSemiBounded hA
    have h2 := ((hS i hi).comp (hasSemiAdjoint_semiAdjoint hA (hS i hi))).pow n |>.isSemiBounded hA
    rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA _ (h1.add hA (h2.smul I)),
      semiInduced_add hA h1 (h2.smul I) (h1.add hA (h2.smul I)),
      semiInduced_smul hA I h2 (h2.smul I),
      semiInducedFinset_modulus_pow s hA S hS hi n,
      semiInducedFinset_adjoint_modulus_pow s hA S hS hi n]
  rwa [h_sum_nr] at hcl

/-- **Corollary 3.14** (`main.tex:941-944`): Taking $k = 1$ and $n = 1$ in Theorem 3.13 yields
$$\omega_A^2(S) \le \frac{1}{\sqrt{2}} \omega_A\big(S^{\sharp_A} S + i S S^{\sharp_A}\big).$$ -/
theorem corollary_3_14 {A S : H →L[ℂ] H} (hA : 0 ≤ A) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius S ^ 2 ≤
      (1 / Real.sqrt 2) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S + I • (S ∘L A.semiAdjoint S)) := by
  have h := theorem_3_13 ({()} : Finset Unit) hA (fun _ ↦ S) (fun _ _ ↦ hS) (n := 1) le_rfl
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_pow,
    pow_one] at h
  exact h

end SumInequalities

end Papers.arxiv_2012_12034

