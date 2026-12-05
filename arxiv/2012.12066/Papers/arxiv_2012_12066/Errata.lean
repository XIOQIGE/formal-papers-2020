module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angshuman R. Goswami and Zsolt Páles, "On approximately convex and affine functions",
arXiv:2012.12066v1 (2020-12-22), https://arxiv.org/abs/2012.12066v1.
Original paper copyright (c) 2020 Angshuman R. Goswami and Zsolt Páles, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_12066.Defs

import Papers.arxiv_2012_12066.Characterizations
import Papers.arxiv_2012_12066.Envelope

/-!
# Compiled-Source Counterexamples and Formalization Notes

Compiling counterexamples and witnesses on genuine open-interval carriers documenting the compiled
statement and proof-step discrepancies in Angshuman R. Goswami and Zsolt Páles, *On approximately
convex and affine functions* (`arXiv:2012.12066v1`, 2020-12-22).

## Main declarations

- `Papers.arxiv_2012_12066.not_isPhiHolderOn_phiStar_of_isPhiSlopeOn_counterexample`: witnesses on
  $(0, 1)$ that a $\Phi$-slope function for a $\Phi$-affine function (with
  $\Phi \in \mathscr{E}_0(I)$ increasing) need not be $\Phi^*$-Hölder unless it is an *absolute*
  $\Phi$-slope function (Proposition 3.4, line 476).
- `Papers.arxiv_2012_12066.prp2_proof_step_missing_two_counterexample`: witnesses on $(-1, 2)$ that
  the displayed sum in line 488 of Proposition 3.4's proof requires the factor $2$ on
  $\Phi(|y - x|)$.
- `Papers.arxiv_2012_12066.lemCCC_intermediate_sum_exits_errorDom`: witnesses on $(-1, 2)$ that the
  intermediate sum $|tx + (1 - t)y| + (1 - t)|x - y|$ in lines 777 and 783 of Lemma 5.2's proof can
  exit $[0, \ell(I))$ even when $|x - y| \in [0, \ell(I))$ (supplementing
  `Papers.arxiv_2012_12066.not_isPhiConvexOn_neg_comp_abs_Ioo_counterexample`).
- `Papers.arxiv_2012_12066.not_isPhiConvexOn_sandwich_lower_witness`: witnesses on $(-1, 2)$ that
  the lower function $g$ in Theorem 5.5 (line 869) can satisfy Equation (30) and
  $g \le \underline{C}_\Phi(f)$ without itself being $\Phi$-convex.

## Source correspondence

- Section 3, Proposition 3.4 (lines 476 and 488):
  `Papers.arxiv_2012_12066.not_isPhiHolderOn_phiStar_of_isPhiSlopeOn_counterexample`,
  `Papers.arxiv_2012_12066.prp2_proof_step_missing_two_counterexample`.
- Section 5, Lemma 5.2 (lines 773, 777, and 783):
  `Papers.arxiv_2012_12066.lemCCC_intermediate_sum_exits_errorDom` (alongside
  `Papers.arxiv_2012_12066.not_isPhiConvexOn_neg_comp_abs_Ioo_counterexample` in `Envelope.lean`).
- Section 5, Theorem 5.5 (line 869):
  `Papers.arxiv_2012_12066.not_isPhiConvexOn_sandwich_lower_witness`.

## Formalization Notes

This module houses the compiling counterexamples referenced by `README.md#formalization-notes`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2012_12066

/-- On the open interval $I = (0, 1)$, $\Phi(t) = \mathbf{1}_{(0,\infty)}(t)$ belongs to
$\mathscr{E}_0(I)$ and is nondecreasing on `errorDom I`, $f = 0$ is $\Phi$-affine on $I$, and
$\varphi(u) = 10\cdot\mathbf{1}_{\{9/10\}}(u)$ is a $\Phi$-slope function for $f$ on $I$, yet
$\varphi$ is not $\Phi^*$-Hölder on $I$ (Proposition 3.4, line 476). -/
theorem not_isPhiHolderOn_phiStar_of_isPhiSlopeOn_counterexample :
    ∃ (I : Set ℝ) (Φ f φ : ℝ → ℝ),
      I.Nonempty ∧ IsOpen I ∧ Convex ℝ I ∧ IsZeroErrorFun I Φ ∧
      MonotoneOn Φ (errorDom I) ∧ IsPhiAffineOn Φ I f ∧ IsPhiSlopeOn Φ I f φ ∧
      ¬ IsPhiHolderOn (phiStar Φ I) I φ := by
  let I : Set ℝ := Set.Ioo (0 : ℝ) 1
  let Φ : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  let f : ℝ → ℝ := 0
  let φ : ℝ → ℝ := fun u ↦ if u = 9 / 10 then 10 else 0
  have hΦ_nonneg : ∀ t : ℝ, 0 ≤ Φ t := fun t ↦ by
    dsimp only [Φ]
    split_ifs <;> norm_num
  refine ⟨I, Φ, f, φ, ⟨1 / 2, by norm_num [I]⟩, isOpen_Ioo, convex_Ioo 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact isZeroErrorFun_iff.mpr
      ⟨isErrorFun_iff.mpr fun t _ ↦ hΦ_nonneg t, by norm_num [Φ]⟩
  · intro x hx y hy hxy
    have hx₀ : 0 ≤ x := (mem_errorDom_iff.mp hx).1
    dsimp only [Φ]
    split_ifs with hx_pos hy_pos
    · exact le_rfl
    · exact absurd (hx_pos.trans_le hxy) hy_pos
    · norm_num
    · exact le_rfl
  · rw [isPhiAffineOn_iff]
    intro x _ y _ t ht
    have h1 := mul_nonneg ht.1 (hΦ_nonneg ((1 - t) * |x - y|))
    have h2 := mul_nonneg (sub_nonneg.mpr ht.2) (hΦ_nonneg (t * |x - y|))
    simp only [f, Pi.zero_apply, mul_zero, sub_zero, abs_zero]
    linarith
  · rw [isPhiSlopeOn_iff]
    intro x hx u _
    rcases eq_or_ne x u with rfl | hxu
    · simp only [f, Pi.zero_apply, sub_self, zero_mul, add_zero, abs_zero, zero_add]
      exact hΦ_nonneg 0
    · have hpos : 0 < |u - x| := abs_sub_pos.mpr hxu.symm
      have hΦux : Φ |u - x| = 1 := ite_eq_left hpos
      simp only [f, Pi.zero_apply, zero_add, hΦux]
      dsimp only [φ]
      split_ifs with hu
      · subst hu
        have hx₁ : x < 1 := (Set.mem_Ioo.mp hx).2
        linarith
      · norm_num
  · intro hhold
    have hhalf : (1 / 2 : ℝ) ∈ I := by norm_num [I]
    have hnine : (9 / 10 : ℝ) ∈ I := by norm_num [I]
    have hle := isPhiHolderOn_iff.mp hhold (1 / 2) hhalf (9 / 10) hnine
    have hdiff : |(1 / 2 : ℝ) - 9 / 10| = 2 / 5 := by norm_num
    have hdom : (2 / 5 : ℝ) ∈ interiorErrorDom I := by
      rw [interiorErrorDom_Ioo]
      norm_num
    rw [hdiff, phiStar_of_mem_interiorErrorDom hdom] at hle
    norm_num [φ, Φ] at hle

/-- On $I = (-1, 2)$ with $\Phi(t) = t^2$, $f(x) = x^2$, and $\varphi(u) = 2u$, $\varphi$ is an
absolute $\Phi$-slope function for $f$ on $I$, yet at $x = 0, y = 1 \in I$ the triangle-inequality
sum $|f(x) - f(y) - (x - y)\varphi(x)| + |f(y) - f(x) - (y - x)\varphi(y)| = 2$ exceeds
$\Phi(|y - x|) = 1$, witnessing the omitted factor of $2$ on line 488 of Proposition 3.4's
proof. -/
theorem prp2_proof_step_missing_two_counterexample :
    IsAbsPhiSlopeOn (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2) (fun x ↦ x ^ 2) (fun u ↦ 2 * u) ∧
      ∃ x ∈ Set.Ioo (-1 : ℝ) 2, ∃ y ∈ Set.Ioo (-1 : ℝ) 2,
        |y - x| ^ 2 < |x ^ 2 - y ^ 2 - (x - y) * (2 * x)| +
          |y ^ 2 - x ^ 2 - (y - x) * (2 * y)| := by
  refine ⟨isAbsPhiSlopeOn_sq_Ioo, 0, by norm_num, 1, by norm_num, ?_⟩
  norm_num

/-- On the bounded open interval $I = (-1, 2)$ of length $3$, taking $x = 1 \in I - I$,
$y = -3/2 \in I - I$, and $t = 1/10 \in [0, 1]$ gives $|x - y| = 5/2 \in \mathrm{errorDom}(I)$,
yet the intermediate argument $|tx + (1 - t)y| + |(1 - t)(x - y)| = 7/2$ exits
$\mathrm{errorDom}(I) = [0, 3)$ (lines 777 and 783 of Lemma 5.2's proof). -/
theorem lemCCC_intermediate_sum_exits_errorDom :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 2 - Set.Ioo (-1 : ℝ) 2,
      ∃ y ∈ Set.Ioo (-1 : ℝ) 2 - Set.Ioo (-1 : ℝ) 2,
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        |x - y| ∈ errorDom (Set.Ioo (-1 : ℝ) 2) ∧
          |t * x + (1 - t) * y| + |(1 - t) * (x - y)| ∉ errorDom (Set.Ioo (-1 : ℝ) 2) := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 2
  have hx : (1 : ℝ) ∈ I - I := by
    rw [show (1 : ℝ) = 1 - 0 by norm_num]
    exact Set.sub_mem_sub (by norm_num [I]) (by norm_num [I])
  have hy : (-3 / 2 : ℝ) ∈ I - I := by
    rw [show (-3 / 2 : ℝ) = 0 - 3 / 2 by norm_num]
    exact Set.sub_mem_sub (by norm_num [I]) (by norm_num [I])
  refine ⟨1, hx, -3 / 2, hy, 1 / 10, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [errorDom_Ioo]
    norm_num
  · rw [errorDom_Ioo]
    norm_num

/-- On $I = (-1, 2)$ with $\Phi = \Phi_{1/2}$, the lower function
$g(u) = -\mathbf{1}_{\{1\}}(u) - \Phi_{1/2}(|u|)$ and upper function
$f(u) = 2\cdot\mathbf{1}_{\{0\}}(u) - \Phi_{1/2}(|u|)$ satisfy the separation inequality
Equation (30) and hence $g \le \underline{C}_\Phi(f)$ on $I$, yet $g$ itself is not $\Phi$-convex
on $I$, showing why Theorem 5.5 (line 869) cannot invoke Theorem 5.3 verbatim without noting that
envelope finiteness suffices. -/
theorem not_isPhiConvexOn_sandwich_lower_witness :
    let I : Set ℝ := Set.Ioo (-1 : ℝ) 2
    let Φ : ℝ → ℝ := powerErrorFun (1 / 2)
    let g : ℝ → ℝ := fun u ↦ (if u = 1 then (-1 : ℝ) else 0) - Φ |u|
    let f : ℝ → ℝ := fun u ↦ (if u = 0 then (2 : ℝ) else 0) - Φ |u|
    IsZeroErrorFun I Φ ∧
      (∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g (t * x + (1 - t) * y) ≤
          t * f x + (1 - t) * f y +
            t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|)) ∧
      (∀ u ∈ I, ((g u : ℝ) : EReal) ≤ lowerPhiConvexEnvelope Φ I f u) ∧
      ¬ IsPhiConvexOn Φ I g := by
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 2
  let Φ : ℝ → ℝ := powerErrorFun (1 / 2)
  let g : ℝ → ℝ := fun u ↦ (if u = 1 then (-1 : ℝ) else 0) - Φ |u|
  let f : ℝ → ℝ := fun u ↦ (if u = 0 then (2 : ℝ) else 0) - Φ |u|
  let h₀ : ℝ → ℝ := fun u ↦ -Φ |u|
  have hh₀ : IsPhiConvexOn Φ I h₀ := by
    rw [isPhiConvexOn_iff]
    intro x _ y _ t ht
    exact isPhiConvexOn_iff.mp
      (isPhiConvexOn_neg_powerErrorFun_abs (p := 1 / 2) ⟨by norm_num, by norm_num⟩)
      x (Set.mem_univ x) y (Set.mem_univ y) t ht
  have hineq : ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g (t * x + (1 - t) * y) ≤
        t * f x + (1 - t) * f y +
          t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|) :=
    exists_between_isPhiConvexOn_imp (convex_Ioo (-1) 2) hh₀
      (fun u _ ↦ ⟨by dsimp only [g, h₀]; split_ifs <;> linarith,
        by dsimp only [f, h₀]; split_ifs <;> linarith⟩)
  refine ⟨isZeroErrorFun_powerErrorFun I (1 / 2), hineq, ?_, ?_⟩
  · intro u _
    rw [le_lowerPhiConvexEnvelope_iff]
    rintro x hx y hy t ht rfl
    rw [EReal.coe_le_coe_iff]
    linarith [hineq x hx y hy t ht]
  · intro hg
    have h := isPhiConvexOn_iff.mp hg 0 (by norm_num [I]) 1 (by norm_num [I])
      (1 / 16) ⟨by norm_num, by norm_num⟩
    have hsqrt_lt : Real.sqrt (15 / 16 : ℝ) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      norm_num
    have hΦ_15 : Φ (15 / 16 : ℝ) = Real.sqrt (15 / 16 : ℝ) := by
      dsimp only [Φ]
      rw [powerErrorFun_of_pos (1 / 2) (by norm_num), Real.sqrt_eq_rpow]
    have hΦ_16 : Φ (1 / 16 : ℝ) = 1 / 4 := by
      dsimp only [Φ]
      rw [powerErrorFun_of_pos (1 / 2) (by norm_num)]
      norm_num [← Real.sqrt_eq_rpow]
    have hΦ_1 : Φ (1 : ℝ) = 1 := by
      dsimp only [Φ]
      rw [powerErrorFun_of_pos (1 / 2) one_pos, Real.one_rpow]
    norm_num [powerErrorFun_zero, hΦ_15, hΦ_16, hΦ_1] at h
    linarith

end Papers.arxiv_2012_12066

end
