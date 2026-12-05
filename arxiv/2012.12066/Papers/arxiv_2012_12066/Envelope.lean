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

/-!
# Section 5: The $\Phi$-Convex Envelope

Monotonicity, pointwise concavity, fixed-point characterization, one-step and iterative
constructions of the largest $\Phi$-convex minorant (the lower $\Phi$-convex envelope), and
sandwich separation theorems for $\Phi$-convex functions on open real intervals, formalizing
Section 5 of Angshuman R. Goswami and Zsolt Páles, *On approximately convex and affine functions*
(`arXiv:2012.12066v1`, 2020-12-22).

## Main declarations

- **Properties and fixed points of the $\underline{C}_\Phi$ operator (Theorem 5.1)**:
  - `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope_mono`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_mono`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_mono_of_minorant`.
  - `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelope_convexComb`,
    `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelopeReal_convexComb`,
    `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelopeReal_convexComb_of_minorant`.
  - `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope_eq_coe_iff_isPhiConvexOn`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_eq_self_of_isPhiConvexOn`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_iff_lowerPhiConvexEnvelopeReal_eq_self`.
- **Auxiliary $\Phi$-convexity of $u \mapsto -\Phi(|u|)$ (Lemma 5.2)**:
  - `Papers.arxiv_2012_12066.isLocalPhiConvexOn_neg_comp_abs`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_neg_comp_abs`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_neg_powerErrorFun_abs`.
- **One-step $\Phi$-convex envelope theorems (Theorem 5.3, Corollary 5.4)**:
  - `Papers.arxiv_2012_12066.isPhiConvexOn_lowerPhiConvexEnvelopeReal_of_ne_bot`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_isLargest_of_isLocalPhiConvexOn`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_isLargest`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_isLargest_of_monotone_subadditive`.
- **$\Phi$-convex sandwich separation (Theorem 5.5, Corollary 5.6)**:
  - `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_imp`,
    `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_of_ineq_of_isLocalPhiConvexOn`,
    `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_of_ineq`,
    `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_iff_of_monotone_subadditive`.
- **Iterative $\Phi$-convex envelope construction (Theorem 5.7)**:
  - `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelopeIter_of_minorant`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeIter_antitone`,
    `Papers.arxiv_2012_12066.tendsto_lowerPhiConvexEnvelopeIter`,
    `Papers.arxiv_2012_12066.iInf_lowerPhiConvexEnvelopeIter_isLargest`.
- **Concrete non-degenerate witnesses**:
  - `Papers.arxiv_2012_12066.isLocalPhiConvexOn_neg_sqrt_Ioo`,
    `Papers.arxiv_2012_12066.not_isPhiConvexOn_neg_comp_abs_Ioo_counterexample`,
    `Papers.arxiv_2012_12066.not_isPhiConvexOn_bump_Ioo`,
    `Papers.arxiv_2012_12066.isPhiConvexOn_lowerPhiConvexEnvelopeReal_bump_Ioo`,
    `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_bump_zero_lt`,
    `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_witness`,
    `Papers.arxiv_2012_12066.not_exists_between_convexOn_witness`.

## Source correspondence

- Section 5, Theorem 5.1: `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope_mono`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_mono`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_mono_of_minorant`,
  `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelope_convexComb`,
  `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelopeReal_convexComb`,
  `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelopeReal_convexComb_of_minorant`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope_eq_coe_iff_isPhiConvexOn`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_eq_self_of_isPhiConvexOn`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_iff_lowerPhiConvexEnvelopeReal_eq_self`.
- Section 5, Lemma 5.2: `Papers.arxiv_2012_12066.isLocalPhiConvexOn_neg_comp_abs`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_neg_comp_abs`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_neg_powerErrorFun_abs`.
- Section 5, Theorem 5.3: `isPhiConvexOn_lowerPhiConvexEnvelopeReal_of_ne_bot`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_isLargest_of_isLocalPhiConvexOn`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_isLargest`.
- Section 5, Corollary 5.4:
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal_isLargest_of_monotone_subadditive`.
- Section 5, Theorem 5.5: `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_imp`,
  `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_of_ineq_of_isLocalPhiConvexOn`,
  `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_of_ineq`.
- Section 5, Corollary 5.6:
  `Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_iff_of_monotone_subadditive`.
- Section 5, Theorem 5.7: `Papers.arxiv_2012_12066.le_lowerPhiConvexEnvelopeIter_of_minorant`,
  `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeIter_antitone`,
  `Papers.arxiv_2012_12066.tendsto_lowerPhiConvexEnvelopeIter`,
  `Papers.arxiv_2012_12066.iInf_lowerPhiConvexEnvelopeIter_isLargest`.

## Formalization Notes

- In Lemma 5.2 (line 773 of `main.tex`), when $I$ is a bounded open interval of length
  $\ell(I) < \infty$, the difference set $J = I - I$ has diameter $2\ell(I)$, so general points
  $x, y \in J$ can have $(1 - t)|x - y| \notin [0, \ell(I))$ where $\Phi \in \mathscr{E}_0(I)$ is
  constrained, and the intermediate sum $|tx + (1 - t)y| + (1 - t)|x - y|$ in lines 777 and 783
  can also exceed $\ell(I)$ (witnessed on $I = (-1, 2)$ by
  `Papers.arxiv_2012_12066.not_isPhiConvexOn_neg_comp_abs_Ioo_counterexample`).
  `Papers.arxiv_2012_12066.IsLocalPhiConvexOn` captures the exact local condition
  $|x - y| \in [0, \ell(I))$ on $I - I$ proved in
  `Papers.arxiv_2012_12066.isLocalPhiConvexOn_neg_comp_abs` and needed in Theorem 5.3,
  Corollary 5.4, Theorem 5.5, and Corollary 5.6.
- In the proof of Theorem 5.5 (line 869 of `main.tex`), Theorem 5.3 is invoked to deduce that
  $\underline{C}_\Phi(f)$ is $\Phi$-convex from $g \le \underline{C}_\Phi(f)$ before a
  $\Phi$-convex minorant of $f$ has been constructed (`g` itself need not be $\Phi$-convex); only
  pointwise finiteness (`lowerPhiConvexEnvelope Φ I f u ≠ ⊥` for $u \in I$) is used in the slope
  argument of Theorem 5.3, as isolated in
  `Papers.arxiv_2012_12066.isPhiConvexOn_lowerPhiConvexEnvelopeReal_of_ne_bot`. Also,
  Equation (30) (line 853) prints `t(\Phi(1-t)|y-x|)` for `t\Phi((1-t)|y-x|)`.
-/

public section

open scoped Pointwise Topology

namespace Papers.arxiv_2012_12066

/-! ### Private `EReal` and finiteness helpers for `lowerPhiConvexEnvelope` -/

private lemma lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {u : ℝ} (hu : u ∈ I) (hbot : lowerPhiConvexEnvelope Φ I f u ≠ ⊥) :
    lowerPhiConvexEnvelope Φ I f u = ((lowerPhiConvexEnvelopeReal Φ I f u : ℝ) : EReal) := by
  rw [lowerPhiConvexEnvelopeReal_def]
  exact (EReal.coe_toReal (lowerPhiConvexEnvelope_lt_top Φ f hu).ne hbot).symm

private lemma lowerPhiConvexEnvelopeReal_le_of_ne_bot {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    {x y t u : ℝ} (hx : x ∈ I) (hy : y ∈ I) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu_eq : t * x + (1 - t) * y = u) (hu : u ∈ I)
    (hbot : lowerPhiConvexEnvelope Φ I f u ≠ ⊥) :
    lowerPhiConvexEnvelopeReal Φ I f u ≤
      t * (f x + Φ ((1 - t) * |y - x|)) + (1 - t) * (f y + Φ (t * |y - x|)) := by
  rw [← EReal.coe_le_coe_iff, ← lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu hbot]
  exact lowerPhiConvexEnvelope_le Φ f hx hy ht hu_eq

private lemma lowerPhiConvexEnvelopeReal_le_self_of_ne_bot {Φ : ℝ → ℝ} {I : Set ℝ}
    (hΦ0 : Φ 0 = 0) {f : ℝ → ℝ} {u : ℝ} (hu : u ∈ I)
    (hbot : lowerPhiConvexEnvelope Φ I f u ≠ ⊥) :
    lowerPhiConvexEnvelopeReal Φ I f u ≤ f u := by
  rw [← EReal.coe_le_coe_iff, ← lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu hbot]
  exact lowerPhiConvexEnvelope_le_coe hΦ0 f hu

private lemma exists_lt_lowerPhiConvexEnvelopeReal_add_of_ne_bot {Φ : ℝ → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} {u ε : ℝ} (hu : u ∈ I) (hbot : lowerPhiConvexEnvelope Φ I f u ≠ ⊥)
    (hε : 0 < ε) :
    ∃ x ∈ I, ∃ y ∈ I, ∃ t ∈ Set.Icc (0 : ℝ) 1, t * x + (1 - t) * y = u ∧
      t * (f x + Φ ((1 - t) * |y - x|)) + (1 - t) * (f y + Φ (t * |y - x|)) <
        lowerPhiConvexEnvelopeReal Φ I f u + ε := by
  have hlt : lowerPhiConvexEnvelope Φ I f u <
      ((lowerPhiConvexEnvelopeReal Φ I f u + ε : ℝ) : EReal) := by
    rw [lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu hbot, EReal.coe_lt_coe_iff]
    linarith
  rw [lowerPhiConvexEnvelope_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨x, hx, y, hy, t, ht, hcomb, rfl⟩, hz⟩ := hlt
  exact ⟨x, hx, y, hy, t, ht, hcomb, EReal.coe_lt_coe_iff.mp hz⟩

private lemma ereal_coe_mul_le_of_nonneg {c R : ℝ} {z : EReal} (hc : 0 ≤ c)
    (hz : z ≤ (R : EReal)) :
    (c : EReal) * z ≤ ((c * R : ℝ) : EReal) := by
  cases z using EReal.rec with
  | bot =>
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · rw [EReal.coe_mul_bot_of_pos hc_pos]
      exact bot_le
  | coe r =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hz) hc
  | top =>
    exact absurd (hz.trans_lt (EReal.coe_lt_top R)) (lt_irrefl ⊤)

/-! ### Monotonicity, concavity, and fixed points of $\underline{C}_\Phi$ (Theorem 5.1) -/

/-- Pointwise monotonicity of the `EReal`-valued lower $\Phi$-convex envelope operator
$\underline{C}_\Phi$ (Theorem 5.1). -/
theorem lowerPhiConvexEnvelope_mono {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ I, f x ≤ g x) (u : ℝ) :
    lowerPhiConvexEnvelope Φ I f u ≤ lowerPhiConvexEnvelope Φ I g u := by
  rw [le_lowerPhiConvexEnvelope_iff]
  intro x hx y hy t ht hu
  refine (lowerPhiConvexEnvelope_le Φ f hx hy ht hu).trans (EReal.coe_le_coe_iff.mpr ?_)
  have h1 : t * f x ≤ t * g x := mul_le_mul_of_nonneg_left (hfg x hx) ht.1
  have h2 : (1 - t) * f y ≤ (1 - t) * g y :=
    mul_le_mul_of_nonneg_left (hfg y hy) (sub_nonneg.mpr ht.2)
  linarith

/-- Pointwise monotonicity of `lowerPhiConvexEnvelopeReal` on $I$ when
`lowerPhiConvexEnvelope Φ I f` is not `⊥` on $I$ (Theorem 5.1). -/
theorem lowerPhiConvexEnvelopeReal_mono {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hf_bot : ∀ u ∈ I, lowerPhiConvexEnvelope Φ I f u ≠ ⊥)
    (hfg : ∀ x ∈ I, f x ≤ g x) :
    ∀ u ∈ I, lowerPhiConvexEnvelopeReal Φ I f u ≤ lowerPhiConvexEnvelopeReal Φ I g u := by
  intro u hu
  have hmono := lowerPhiConvexEnvelope_mono (Φ := Φ) hfg u
  have hf_u : lowerPhiConvexEnvelope Φ I f u ≠ ⊥ := hf_bot u hu
  have hg_u : lowerPhiConvexEnvelope Φ I g u ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmono
    exact hf_u (le_bot_iff.mp hmono)
  rw [← EReal.coe_le_coe_iff, ← lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu hf_u,
    ← lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu hg_u]
  exact hmono

/-- Pointwise monotonicity of `lowerPhiConvexEnvelopeReal` on $I$ when $f$ admits a $\Phi$-convex
minorant on $I$ (Theorem 5.1). -/
theorem lowerPhiConvexEnvelopeReal_mono_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f g g₀ : ℝ → ℝ}
    (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀f : ∀ x ∈ I, g₀ x ≤ f x) (hfg : ∀ x ∈ I, f x ≤ g x) :
    ∀ u ∈ I, lowerPhiConvexEnvelopeReal Φ I f u ≤ lowerPhiConvexEnvelopeReal Φ I g u :=
  lowerPhiConvexEnvelopeReal_mono
    (fun u _ ↦ lowerPhiConvexEnvelope_ne_bot_of_minorant hg₀ hg₀f u) hfg

/-- Pointwise concavity of the `EReal`-valued lower $\Phi$-convex envelope operator
$\underline{C}_\Phi$ (Theorem 5.1). -/
theorem le_lowerPhiConvexEnvelope_convexComb {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    (lam : EReal) * lowerPhiConvexEnvelope Φ I f u +
        ((1 - lam : ℝ) : EReal) * lowerPhiConvexEnvelope Φ I g u ≤
      lowerPhiConvexEnvelope Φ I (fun x ↦ lam * f x + (1 - lam) * g x) u := by
  rw [le_lowerPhiConvexEnvelope_iff]
  intro x hx y hy t ht hu_eq
  have hlam' : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have h1 := ereal_coe_mul_le_of_nonneg hlam.1 (lowerPhiConvexEnvelope_le Φ f hx hy ht hu_eq)
  have h2 := ereal_coe_mul_le_of_nonneg hlam' (lowerPhiConvexEnvelope_le Φ g hx hy ht hu_eq)
  refine (add_le_add h1 h2).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Pointwise concavity of `lowerPhiConvexEnvelopeReal` on $I$ when both envelopes are finite on
$I$ (Theorem 5.1). -/
theorem le_lowerPhiConvexEnvelopeReal_convexComb {Φ : ℝ → ℝ} {I : Set ℝ} {f g : ℝ → ℝ}
    (hf_bot : ∀ u ∈ I, lowerPhiConvexEnvelope Φ I f u ≠ ⊥)
    (hg_bot : ∀ u ∈ I, lowerPhiConvexEnvelope Φ I g u ≠ ⊥) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∀ u ∈ I, lam * lowerPhiConvexEnvelopeReal Φ I f u +
        (1 - lam) * lowerPhiConvexEnvelopeReal Φ I g u ≤
      lowerPhiConvexEnvelopeReal Φ I (fun x ↦ lam * f x + (1 - lam) * g x) u := by
  intro u hu
  have hcomb := le_lowerPhiConvexEnvelope_convexComb (Φ := Φ) (I := I) (f := f) (g := g) hlam u
  rw [lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu (hf_bot u hu),
    lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu (hg_bot u hu),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hcomb
  have hfg_bot : lowerPhiConvexEnvelope Φ I (fun x ↦ lam * f x + (1 - lam) * g x) u ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcomb
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hcomb)
  rw [lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu hfg_bot, EReal.coe_le_coe_iff] at hcomb
  exact hcomb

/-- Pointwise concavity of `lowerPhiConvexEnvelopeReal` on $I$ when $f$ and $g$ admit $\Phi$-convex
minorants (Theorem 5.1). -/
theorem le_lowerPhiConvexEnvelopeReal_convexComb_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ}
    {f g f₀ g₀ : ℝ → ℝ} (hf₀ : IsPhiConvexOn Φ I f₀) (hf₀f : ∀ x ∈ I, f₀ x ≤ f x)
    (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀g : ∀ x ∈ I, g₀ x ≤ g x) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∀ u ∈ I, lam * lowerPhiConvexEnvelopeReal Φ I f u +
        (1 - lam) * lowerPhiConvexEnvelopeReal Φ I g u ≤
      lowerPhiConvexEnvelopeReal Φ I (fun x ↦ lam * f x + (1 - lam) * g x) u :=
  le_lowerPhiConvexEnvelopeReal_convexComb
    (fun u _ ↦ lowerPhiConvexEnvelope_ne_bot_of_minorant hf₀ hf₀f u)
    (fun u _ ↦ lowerPhiConvexEnvelope_ne_bot_of_minorant hg₀ hg₀g u) hlam

/-- Fixed-point characterization of $\underline{C}_\Phi$ (Theorem 5.1): on a convex set $I$ with
$\Phi(0) = 0$, $\underline{C}_\Phi(f)(u) = f(u)$ for all $u \in I$ if and only if $f$ is
$\Phi$-convex on $I$. -/
theorem lowerPhiConvexEnvelope_eq_coe_iff_isPhiConvexOn {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hconv : Convex ℝ I) :
    (∀ u ∈ I, lowerPhiConvexEnvelope Φ I f u = (f u : EReal)) ↔ IsPhiConvexOn Φ I f := by
  refine ⟨fun heq ↦ ?_, fun hf u hu ↦
    le_antisymm (lowerPhiConvexEnvelope_le_coe hΦ0 f hu)
      (coe_le_lowerPhiConvexEnvelope_of_minorant hf (fun _ _ ↦ le_rfl) u)⟩
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have hu : t * x + (1 - t) * y ∈ I :=
    hconv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  have hle := lowerPhiConvexEnvelope_le Φ f hx hy ht rfl
  rw [heq _ hu, EReal.coe_le_coe_iff, abs_sub_comm y x] at hle
  linarith

/-- Every $\Phi$-convex function $f$ on $I$ with $\Phi(0) = 0$ is a fixed point of
`lowerPhiConvexEnvelopeReal Φ I` on $I$ (Theorem 5.1). -/
theorem lowerPhiConvexEnvelopeReal_eq_self_of_isPhiConvexOn {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hΦ0 : Φ 0 = 0) (hf : IsPhiConvexOn Φ I f) :
    ∀ u ∈ I, lowerPhiConvexEnvelopeReal Φ I f u = f u :=
  fun _ hu ↦ le_antisymm
    (lowerPhiConvexEnvelopeReal_le_self_of_minorant hΦ0 hf (fun _ _ ↦ le_rfl) hu)
    (le_lowerPhiConvexEnvelopeReal_of_minorant hf (fun _ _ ↦ le_rfl) hu)

/-- Real-valued fixed-point characterization of `lowerPhiConvexEnvelopeReal` on a convex set $I$
when $f$ admits a $\Phi$-convex minorant (Theorem 5.1). -/
theorem isPhiConvexOn_iff_lowerPhiConvexEnvelopeReal_eq_self {Φ : ℝ → ℝ} {I : Set ℝ}
    {f g₀ : ℝ → ℝ} (hΦ0 : Φ 0 = 0) (hconv : Convex ℝ I) (hg₀ : IsPhiConvexOn Φ I g₀)
    (hg₀f : ∀ x ∈ I, g₀ x ≤ f x) :
    IsPhiConvexOn Φ I f ↔ ∀ u ∈ I, lowerPhiConvexEnvelopeReal Φ I f u = f u := by
  refine ⟨lowerPhiConvexEnvelopeReal_eq_self_of_isPhiConvexOn hΦ0, fun heq ↦ ?_⟩
  refine (lowerPhiConvexEnvelope_eq_coe_iff_isPhiConvexOn hΦ0 hconv).mp fun u hu ↦ ?_
  rw [lowerPhiConvexEnvelope_eq_coe_real_of_minorant hg₀ hg₀f hu, heq u hu]

/-! ### Auxiliary $\Phi$-convexity of $u \mapsto -\Phi(|u|)$ (Lemma 5.2) -/

private lemma phi_le_add_of_le_add {I : Set ℝ} {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hΦ_mono : MonotoneOn Φ (errorDom I)) (hΦ_sub : SubadditiveOn Φ (errorDom I))
    {c a b : ℝ} (hc : c ∈ errorDom I) (ha : a ∈ errorDom I) (hb : b ∈ errorDom I)
    (hcab : c ≤ a + b) :
    Φ c ≤ Φ a + Φ b := by
  rcases le_or_gt c a with hca | hac
  · have h1 : Φ c ≤ Φ a := hΦ_mono hc ha hca
    have h2 : 0 ≤ Φ b := isErrorFun_iff.mp hΦ b hb
    linarith
  · let b' : ℝ := c - a
    have ha0 : 0 ≤ a := (mem_errorDom_iff.mp ha).1
    have hb'_dom : b' ∈ errorDom I :=
      mem_errorDom_of_le (sub_nonneg.mpr hac.le) (by dsimp only [b']; linarith) hc
    have hsum_eq : a + b' = c := by dsimp only [b']; ring
    have hsub := subadditiveOn_iff.mp hΦ_sub a ha b' hb'_dom (hsum_eq ▸ hc)
    have hmono : Φ b' ≤ Φ b := hΦ_mono hb'_dom hb (by dsimp only [b']; linarith)
    rw [hsum_eq] at hsub
    linarith

private lemma abs_mem_errorDom_of_mem_sub_self {I : Set ℝ} (hI_open : IsOpen I) {u : ℝ}
    (hu : u ∈ I - I) : |u| ∈ errorDom I := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hu
  exact abs_sub_mem_errorDom_of_mem hI_open hx hy

/-- Local-difference $\Phi$-convexity of $\Psi(u) = -\Phi(|u|)$ on $I - I$ relative to
`errorDom I` for any open convex set $I \subseteq \mathbb{R}$ and any nondecreasing subadditive
error function $\Phi$ on `errorDom I` (Lemma 5.2). -/
theorem isLocalPhiConvexOn_neg_comp_abs {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) (hΦ_mono : MonotoneOn Φ (errorDom I))
    (hΦ_sub : SubadditiveOn Φ (errorDom I)) :
    IsLocalPhiConvexOn Φ I (I - I) (fun u ↦ -Φ |u|) := by
  rw [isLocalPhiConvexOn_iff]
  intro x hx y hy hxy t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  let z : ℝ := t * x + (1 - t) * y
  have hz : z ∈ I - I := (convex_sub_self hI_conv) hx hy ht.1 ht'.1 (add_sub_cancel _ _)
  have hx_dom : |x| ∈ errorDom I := abs_mem_errorDom_of_mem_sub_self hI_open hx
  have hy_dom : |y| ∈ errorDom I := abs_mem_errorDom_of_mem_sub_self hI_open hy
  have hz_dom : |z| ∈ errorDom I := abs_mem_errorDom_of_mem_sub_self hI_open hz
  have h1_dom : (1 - t) * |x - y| ∈ errorDom I :=
    mem_errorDom_of_le (mul_nonneg ht'.1 (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) ht'.2) hxy
  have h2_dom : t * |x - y| ∈ errorDom I :=
    mem_errorDom_of_le (mul_nonneg ht.1 (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) ht.2) hxy
  have htri_x : |x| ≤ |z| + (1 - t) * |x - y| := by
    calc
      |x| = |z + (1 - t) * (x - y)| := by dsimp only [z]; ring_nf
      _ ≤ |z| + |(1 - t) * (x - y)| := abs_add_le _ _
      _ = |z| + (1 - t) * |x - y| := by rw [abs_mul, abs_of_nonneg ht'.1]
  have htri_y : |y| ≤ |z| + t * |x - y| := by
    calc
      |y| = |z + -(t * (x - y))| := by dsimp only [z]; ring_nf
      _ ≤ |z| + |-(t * (x - y))| := abs_add_le _ _
      _ = |z| + t * |x - y| := by rw [abs_neg, abs_mul, abs_of_nonneg ht.1]
  have hΦx : Φ |x| ≤ Φ |z| + Φ ((1 - t) * |x - y|) :=
    phi_le_add_of_le_add hΦ hΦ_mono hΦ_sub hx_dom hz_dom h1_dom htri_x
  have hΦy : Φ |y| ≤ Φ |z| + Φ (t * |x - y|) :=
    phi_le_add_of_le_add hΦ hΦ_mono hΦ_sub hy_dom hz_dom h2_dom htri_y
  have hmul_x := mul_le_mul_of_nonneg_left hΦx ht.1
  have hmul_y := mul_le_mul_of_nonneg_left hΦy ht'.1
  dsimp only [z] at hmul_x hmul_y
  linarith

/-- Global $\Phi$-convexity of $\Psi(u) = -\Phi(|u|)$ on $I - I$ when $\Phi$ is a nondecreasing
subadditive error function on `errorDom (I - I)` (Lemma 5.2). -/
theorem isPhiConvexOn_neg_comp_abs {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {Φ : ℝ → ℝ} (hΦ : IsErrorFun (I - I) Φ) (hΦ_mono : MonotoneOn Φ (errorDom (I - I)))
    (hΦ_sub : SubadditiveOn Φ (errorDom (I - I))) :
    IsPhiConvexOn Φ (I - I) (fun u ↦ -Φ |u|) := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have ⟨a, ha, _, _, _⟩ := hx
  have h0 : (0 : ℝ) ∈ I - I := sub_self a ▸ Set.sub_mem_sub ha ha
  have hx' : x ∈ (I - I) - (I - I) := (sub_zero x) ▸ Set.sub_mem_sub hx h0
  have hy' : y ∈ (I - I) - (I - I) := (sub_zero y) ▸ Set.sub_mem_sub hy h0
  have hxy : |x - y| ∈ errorDom (I - I) :=
    abs_sub_mem_errorDom_of_mem (isOpen_sub_self hI_open) hx hy
  exact isLocalPhiConvexOn_iff.mp
    (isLocalPhiConvexOn_neg_comp_abs (isOpen_sub_self hI_open) (convex_sub_self hI_conv)
      hΦ hΦ_mono hΦ_sub) x hx' y hy' hxy t ht

/-- For $p \in [0, 1]$, $\Psi_p(u) = -\Phi_p(|u|)$ is $\Phi_p$-convex on $\mathbb{R}$
(Lemma 5.2). -/
theorem isPhiConvexOn_neg_powerErrorFun_abs {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsPhiConvexOn (powerErrorFun p) Set.univ (fun u ↦ -powerErrorFun p |u|) := by
  have hmono : MonotoneOn (powerErrorFun p) (errorDom (Set.univ : Set ℝ)) := by
    rw [errorDom_univ]
    exact monotoneOn_powerErrorFun_of_nonneg hp.1
  have hsub : SubadditiveOn (powerErrorFun p) (errorDom (Set.univ : Set ℝ)) := by
    rw [errorDom_univ]
    exact subadditiveOn_powerErrorFun_of_mem_Icc hp
  have hloc := isLocalPhiConvexOn_neg_comp_abs isOpen_univ convex_univ
    (isErrorFun_powerErrorFun Set.univ p) hmono hsub
  have huniv : (Set.univ : Set ℝ) - Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ (sub_zero u) ▸ Set.sub_mem_sub (Set.mem_univ u) (Set.mem_univ 0)
  rw [huniv, isLocalPhiConvexOn_iff_isPhiConvexOn_of_ediam_eq_top ediam_real_univ] at hloc
  exact hloc

/-! ### One-step $\Phi$-convex envelope (Theorem 5.3, Corollary 5.4) -/

/-- Core regularity theorem of Theorem 5.3: on an open convex set $I \subseteq \mathbb{R}$ with
$\Phi(0) = 0$ and `IsLocalPhiConvexOn Φ I (I - I) (fun u ↦ -Φ |u|)`, whenever
`lowerPhiConvexEnvelope Φ I f` is not `⊥` at any point of $I$, `lowerPhiConvexEnvelopeReal Φ I f`
is $\Phi$-convex on $I$. -/
theorem isPhiConvexOn_lowerPhiConvexEnvelopeReal_of_ne_bot {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΨ : IsLocalPhiConvexOn Φ I (I - I) (fun u ↦ -Φ |u|)) {f : ℝ → ℝ}
    (hbot : ∀ u ∈ I, lowerPhiConvexEnvelope Φ I f u ≠ ⊥) :
    IsPhiConvexOn Φ I (lowerPhiConvexEnvelopeReal Φ I f) := by
  let g : ℝ → ℝ := lowerPhiConvexEnvelopeReal Φ I f
  have hsec : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
      (g u - f x - Φ (u - x)) / (u - x) ≤ (f y + Φ (y - u) - g u) / (y - u) := by
    intro x hx u hu y hy hxu huy
    have hux : 0 < u - x := sub_pos.mpr hxu
    have hyu : 0 < y - u := sub_pos.mpr huy
    have hyx : 0 < y - x := by linarith
    let t : ℝ := (y - u) / (y - x)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hyu.le hyx.le, (div_le_one hyx).mpr (by linarith)⟩
    have hcomb : t * x + (1 - t) * y = u := by
      dsimp only [t]; field_simp [hyx.ne']; ring
    have habs : |y - x| = y - x := abs_of_pos hyx
    have h1t : (1 - t) * (y - x) = u - x := by
      dsimp only [t]; field_simp [hyx.ne']; ring
    have ht' : t * (y - x) = y - u := by
      dsimp only [t]; field_simp [hyx.ne']
    have hgu : g u ≤ t * (f x + Φ (u - x)) + (1 - t) * (f y + Φ (y - u)) := by
      have h := lowerPhiConvexEnvelopeReal_le_of_ne_bot hx hy ht hcomb hu (hbot u hu)
      rwa [habs, h1t, ht'] at h
    have hmul := mul_le_mul_of_nonneg_left hgu hyx.le
    have hrhs : (y - x) * (t * (f x + Φ (u - x)) + (1 - t) * (f y + Φ (y - u))) =
        (y - u) * (f x + Φ (u - x)) + (u - x) * (f y + Φ (y - u)) := by
      dsimp only [t]; field_simp [hyx.ne']; ring
    rw [hrhs] at hmul
    rw [div_le_div_iff₀ hux hyu]
    linarith
  let S : ℝ → Set ℝ := fun u ↦
    {w : ℝ | ∃ x ∈ I, x < u ∧ w = (g u - f x - Φ (u - x)) / (u - x)}
  let φ : ℝ → ℝ := fun u ↦ sSup (S u)
  have huz_le : ∀ u ∈ I, ∀ z ∈ I, g u + (z - u) * φ u ≤ f z + Φ |z - u| := by
    intro u hu z hz
    obtain ⟨⟨x₀, hx₀, hx₀u⟩, ⟨y₀, hy₀, huy₀⟩⟩ := exists_lt_and_gt_of_mem hI_open hu
    have hne : (S u).Nonempty := ⟨_, x₀, hx₀, hx₀u, rfl⟩
    have hbdd : BddAbove (S u) := by
      refine ⟨(f y₀ + Φ (y₀ - u) - g u) / (y₀ - u), ?_⟩
      rintro _ ⟨x', hx', hx'u, rfl⟩
      exact hsec x' hx' u hu y₀ hy₀ hx'u huy₀
    rcases lt_trichotomy z u with hzu | rfl | huz
    · have huz_pos : 0 < u - z := sub_pos.mpr hzu
      have hle : (g u - f z - Φ (u - z)) / (u - z) ≤ φ u := le_csSup hbdd ⟨z, hz, hzu, rfl⟩
      rw [div_le_iff₀ huz_pos] at hle
      rw [abs_sub_comm, abs_of_pos huz_pos]
      linarith
    · have hgu : g z ≤ f z := lowerPhiConvexEnvelopeReal_le_self_of_ne_bot hΦ0 hu (hbot z hu)
      simp only [sub_self, zero_mul, add_zero, abs_zero, hΦ0]
      exact hgu
    · have hzu_pos : 0 < z - u := sub_pos.mpr huz
      have hle : φ u ≤ (f z + Φ (z - u) - g u) / (z - u) := by
        refine csSup_le hne ?_
        rintro _ ⟨x', hx', hx'u, rfl⟩
        exact hsec x' hx' u hu z hz hx'u huz
      rw [le_div_iff₀ hzu_pos] at hle
      rw [abs_of_pos hzu_pos]
      linarith
  have hslope : IsPhiSlopeOn Φ I g φ := by
    rw [isPhiSlopeOn_iff]
    intro v hv u hu
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨x, hx, y, hy, t, ht, hv_eq, h_eps⟩ :=
      exists_lt_lowerPhiConvexEnvelopeReal_add_of_ne_bot hv (hbot v hv) hε
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hux := mul_le_mul_of_nonneg_left (huz_le u hu x hx) ht.1
    have huy := mul_le_mul_of_nonneg_left (huz_le u hu y hy) ht'
    have hcomb_aff : g u + (v - u) * φ u =
        t * (g u + (x - u) * φ u) + (1 - t) * (g u + (y - u) * φ u) := by
      rw [← hv_eq]; ring
    have hxy_dom : |(x - u) - (y - u)| ∈ errorDom I := by
      rw [show (x - u) - (y - u) = x - y by ring]
      exact abs_sub_mem_errorDom_of_mem hI_open hx hy
    have hΨ_ineq := isLocalPhiConvexOn_iff.mp hΨ (x - u) (Set.sub_mem_sub hx hu)
      (y - u) (Set.sub_mem_sub hy hu) hxy_dom t ht
    rw [show t * (x - u) + (1 - t) * (y - u) = v - u by rw [← hv_eq]; ring,
      show (x - u) - (y - u) = x - y by ring, abs_sub_comm x y, abs_sub_comm v u] at hΨ_ineq
    dsimp only [g] at hux huy hcomb_aff ⊢
    linarith
  exact hslope.isPhiConvexOn hI_conv

/-- One-step characterization of the lower $\Phi$-convex envelope (Theorem 5.3 under local
difference $\Phi$-convexity of $u \mapsto -\Phi(|u|)$): if $f$ admits a $\Phi$-convex minorant on
an open convex set $I$ and $\Phi(0) = 0$, then `lowerPhiConvexEnvelopeReal Φ I f` is the largest
$\Phi$-convex function $\le f$ on $I$. -/
theorem lowerPhiConvexEnvelopeReal_isLargest_of_isLocalPhiConvexOn {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΨ : IsLocalPhiConvexOn Φ I (I - I) (fun u ↦ -Φ |u|)) {f g₀ : ℝ → ℝ}
    (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀f : ∀ u ∈ I, g₀ u ≤ f u) :
    IsPhiConvexOn Φ I (lowerPhiConvexEnvelopeReal Φ I f) ∧
      (∀ u ∈ I, lowerPhiConvexEnvelopeReal Φ I f u ≤ f u) ∧
      (∀ h : ℝ → ℝ, IsPhiConvexOn Φ I h → (∀ u ∈ I, h u ≤ f u) →
        ∀ u ∈ I, h u ≤ lowerPhiConvexEnvelopeReal Φ I f u) :=
  ⟨isPhiConvexOn_lowerPhiConvexEnvelopeReal_of_ne_bot hI_open hI_conv hΦ0 hΨ
      (fun u _ ↦ lowerPhiConvexEnvelope_ne_bot_of_minorant hg₀ hg₀f u),
    fun _ hu ↦ lowerPhiConvexEnvelopeReal_le_self_of_minorant hΦ0 hg₀ hg₀f hu,
    fun _ hh hhf _ hu ↦ le_lowerPhiConvexEnvelopeReal_of_minorant hh hhf hu⟩

/-- Literal statement of Theorem 5.3 assuming global $\Phi$-convexity of $u \mapsto -\Phi(|u|)$ on
$I - I$: if $f$ admits a $\Phi$-convex minorant on $I$, then `lowerPhiConvexEnvelopeReal Φ I f` is
the largest $\Phi$-convex function $\le f$ on $I$. -/
theorem lowerPhiConvexEnvelopeReal_isLargest {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΨ : IsPhiConvexOn Φ (I - I) (fun u ↦ -Φ |u|)) {f g₀ : ℝ → ℝ}
    (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀f : ∀ u ∈ I, g₀ u ≤ f u) :
    IsPhiConvexOn Φ I (lowerPhiConvexEnvelopeReal Φ I f) ∧
      (∀ u ∈ I, lowerPhiConvexEnvelopeReal Φ I f u ≤ f u) ∧
      (∀ h : ℝ → ℝ, IsPhiConvexOn Φ I h → (∀ u ∈ I, h u ≤ f u) →
        ∀ u ∈ I, h u ≤ lowerPhiConvexEnvelopeReal Φ I f u) :=
  lowerPhiConvexEnvelopeReal_isLargest_of_isLocalPhiConvexOn hI_open hI_conv hΦ0
    hΨ.isLocalPhiConvexOn hg₀ hg₀f

/-- Corollary 5.4: for any open convex set $I \subseteq \mathbb{R}$, any nondecreasing
subadditive error function $\Phi \in \mathscr{E}_0(I)$, and any $f$ admitting a $\Phi$-convex
minorant on $I$, `lowerPhiConvexEnvelopeReal Φ I f` is the largest $\Phi$-convex function $\le f$
on $I$. -/
theorem lowerPhiConvexEnvelopeReal_isLargest_of_monotone_subadditive {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ)
    (hΦ_mono : MonotoneOn Φ (errorDom I)) (hΦ_sub : SubadditiveOn Φ (errorDom I))
    {f g₀ : ℝ → ℝ} (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀f : ∀ u ∈ I, g₀ u ≤ f u) :
    IsPhiConvexOn Φ I (lowerPhiConvexEnvelopeReal Φ I f) ∧
      (∀ u ∈ I, lowerPhiConvexEnvelopeReal Φ I f u ≤ f u) ∧
      (∀ h : ℝ → ℝ, IsPhiConvexOn Φ I h → (∀ u ∈ I, h u ≤ f u) →
        ∀ u ∈ I, h u ≤ lowerPhiConvexEnvelopeReal Φ I f u) :=
  lowerPhiConvexEnvelopeReal_isLargest_of_isLocalPhiConvexOn hI_open hI_conv hΦ.map_zero
    (isLocalPhiConvexOn_neg_comp_abs hI_open hI_conv hΦ.isErrorFun hΦ_mono hΦ_sub) hg₀ hg₀f

/-! ### Sandwich separation by $\Phi$-convex functions (Theorem 5.5, Corollary 5.6) -/

/-- Forward direction of Theorem 5.5: if a $\Phi$-convex function $h$ separates $g \le h \le f$ on
a convex set $I$, then $g$ and $f$ satisfy the two-point $\Phi$-separation inequality
Equation (30). -/
theorem exists_between_isPhiConvexOn_imp {Φ : ℝ → ℝ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    {f g h : ℝ → ℝ} (hh : IsPhiConvexOn Φ I h) (hghf : ∀ u ∈ I, g u ≤ h u ∧ h u ≤ f u) :
    ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g (t * x + (1 - t) * y) ≤
        t * f x + (1 - t) * f y + t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|) := by
  intro x hx y hy t ht
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hu : t * x + (1 - t) * y ∈ I := hI_conv hx hy ht.1 ht' (add_sub_cancel _ _)
  have hgu : g (t * x + (1 - t) * y) ≤ h (t * x + (1 - t) * y) := (hghf _ hu).1
  have hh_cvx := isPhiConvexOn_iff.mp hh x hx y hy t ht
  rw [abs_sub_comm x y] at hh_cvx
  have hfx : t * h x ≤ t * f x := mul_le_mul_of_nonneg_left (hghf x hx).2 ht.1
  have hfy : (1 - t) * h y ≤ (1 - t) * f y := mul_le_mul_of_nonneg_left (hghf y hy).2 ht'
  linarith

/-- Converse direction of Theorem 5.5 under local-difference $\Phi$-convexity of
$u \mapsto -\Phi(|u|)$: the two-point $\Phi$-separation inequality Equation (30) implies the
existence of a $\Phi$-convex separator $h$ with $g \le h \le f$ on $I$. -/
theorem exists_between_isPhiConvexOn_of_ineq_of_isLocalPhiConvexOn {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΨ : IsLocalPhiConvexOn Φ I (I - I) (fun u ↦ -Φ |u|)) {f g : ℝ → ℝ}
    (hineq : ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g (t * x + (1 - t) * y) ≤
        t * f x + (1 - t) * f y + t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|)) :
    ∃ h : ℝ → ℝ, IsPhiConvexOn Φ I h ∧ ∀ u ∈ I, g u ≤ h u ∧ h u ≤ f u := by
  have hg_le : ∀ u ∈ I, ((g u : ℝ) : EReal) ≤ lowerPhiConvexEnvelope Φ I f u := by
    intro u _
    rw [le_lowerPhiConvexEnvelope_iff]
    rintro x hx y hy t ht rfl
    rw [EReal.coe_le_coe_iff]
    linarith [hineq x hx y hy t ht]
  have hbot : ∀ u ∈ I, lowerPhiConvexEnvelope Φ I f u ≠ ⊥ := by
    intro u hu hbot_u
    have h := hg_le u hu
    rw [hbot_u] at h
    exact EReal.coe_ne_bot (g u) (le_bot_iff.mp h)
  refine ⟨lowerPhiConvexEnvelopeReal Φ I f,
    isPhiConvexOn_lowerPhiConvexEnvelopeReal_of_ne_bot hI_open hI_conv hΦ0 hΨ hbot,
    fun u hu ↦ ⟨?_, lowerPhiConvexEnvelopeReal_le_self_of_ne_bot hΦ0 hu (hbot u hu)⟩⟩
  have h := hg_le u hu
  rwa [lowerPhiConvexEnvelope_eq_coe_real_of_ne_bot hu (hbot u hu), EReal.coe_le_coe_iff] at h

/-- Converse direction of Theorem 5.5 under global $\Phi$-convexity of $u \mapsto -\Phi(|u|)$ on
$I - I$. -/
theorem exists_between_isPhiConvexOn_of_ineq {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΨ : IsPhiConvexOn Φ (I - I) (fun u ↦ -Φ |u|)) {f g : ℝ → ℝ}
    (hineq : ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g (t * x + (1 - t) * y) ≤
        t * f x + (1 - t) * f y + t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|)) :
    ∃ h : ℝ → ℝ, IsPhiConvexOn Φ I h ∧ ∀ u ∈ I, g u ≤ h u ∧ h u ≤ f u :=
  exists_between_isPhiConvexOn_of_ineq_of_isLocalPhiConvexOn hI_open hI_conv hΦ0
    hΨ.isLocalPhiConvexOn hineq

/-- Corollary 5.6: for an open convex set $I \subseteq \mathbb{R}$ and a nondecreasing
subadditive error function $\Phi \in \mathscr{E}_0(I)$, a $\Phi$-convex separator $g \le h \le f$
exists on $I$ if and only if $g$ and $f$ satisfy Equation (30) on $I$. -/
theorem exists_between_isPhiConvexOn_iff_of_monotone_subadditive {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {Φ : ℝ → ℝ} (hΦ : IsZeroErrorFun I Φ)
    (hΦ_mono : MonotoneOn Φ (errorDom I)) (hΦ_sub : SubadditiveOn Φ (errorDom I))
    {f g : ℝ → ℝ} :
    (∃ h : ℝ → ℝ, IsPhiConvexOn Φ I h ∧ ∀ u ∈ I, g u ≤ h u ∧ h u ≤ f u) ↔
      ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g (t * x + (1 - t) * y) ≤
          t * f x + (1 - t) * f y + t * Φ ((1 - t) * |y - x|) + (1 - t) * Φ (t * |y - x|) :=
  ⟨fun ⟨_, hh, hghf⟩ ↦ exists_between_isPhiConvexOn_imp hI_conv hh hghf,
    exists_between_isPhiConvexOn_of_ineq_of_isLocalPhiConvexOn hI_open hI_conv hΦ.map_zero
      (isLocalPhiConvexOn_neg_comp_abs hI_open hI_conv hΦ.isErrorFun hΦ_mono hΦ_sub)⟩

/-! ### Iterative construction of the $\Phi$-convex envelope (Theorem 5.7) -/

/-- Every $\Phi$-convex minorant $h \le f$ on $I$ remains below every iterate
`lowerPhiConvexEnvelopeIter Φ I f n` on $I$ (Theorem 5.7). -/
theorem le_lowerPhiConvexEnvelopeIter_of_minorant {Φ : ℝ → ℝ} {I : Set ℝ} {f h : ℝ → ℝ}
    (hh : IsPhiConvexOn Φ I h) (hhf : ∀ u ∈ I, h u ≤ f u) :
    ∀ n u, u ∈ I → h u ≤ lowerPhiConvexEnvelopeIter Φ I f n u
  | 0, u, hu => by simpa only [lowerPhiConvexEnvelopeIter_zero] using hhf u hu
  | n + 1, u, hu => by
      rw [lowerPhiConvexEnvelopeIter_succ]
      exact le_lowerPhiConvexEnvelopeReal_of_minorant hh
        (le_lowerPhiConvexEnvelopeIter_of_minorant hh hhf n) hu

/-- When $\Phi(0) = 0$ and $f$ admits a $\Phi$-convex minorant on $I$, the sequence of iterates
`lowerPhiConvexEnvelopeIter Φ I f n u` is antitone in $n$ at every $u \in I$ (Theorem 5.7). -/
theorem lowerPhiConvexEnvelopeIter_antitone {Φ : ℝ → ℝ} {I : Set ℝ} (hΦ0 : Φ 0 = 0)
    {f g₀ : ℝ → ℝ} (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀f : ∀ u ∈ I, g₀ u ≤ f u) :
    ∀ u ∈ I, Antitone (fun n ↦ lowerPhiConvexEnvelopeIter Φ I f n u) := by
  intro u hu
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [lowerPhiConvexEnvelopeIter_succ]
  exact lowerPhiConvexEnvelopeReal_le_self_of_minorant hΦ0 hg₀
    (le_lowerPhiConvexEnvelopeIter_of_minorant hg₀ hg₀f n) hu

private lemma bddBelow_range_lowerPhiConvexEnvelopeIter {Φ : ℝ → ℝ} {I : Set ℝ}
    {f g₀ : ℝ → ℝ} (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀f : ∀ u ∈ I, g₀ u ≤ f u)
    {u : ℝ} (hu : u ∈ I) :
    BddBelow (Set.range (fun n ↦ lowerPhiConvexEnvelopeIter Φ I f n u)) := by
  refine ⟨g₀ u, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_lowerPhiConvexEnvelopeIter_of_minorant hg₀ hg₀f n u hu

/-- Pointwise convergence of `lowerPhiConvexEnvelopeIter Φ I f n u` to its infimum on $I$ when
$\Phi(0) = 0$ and $f$ admits a $\Phi$-convex minorant (Theorem 5.7). -/
theorem tendsto_lowerPhiConvexEnvelopeIter {Φ : ℝ → ℝ} {I : Set ℝ} (hΦ0 : Φ 0 = 0)
    {f g₀ : ℝ → ℝ} (hg₀ : IsPhiConvexOn Φ I g₀) (hg₀f : ∀ u ∈ I, g₀ u ≤ f u) :
    ∀ u ∈ I, Filter.Tendsto (fun n ↦ lowerPhiConvexEnvelopeIter Φ I f n u)
      Filter.atTop (𝓝 (⨅ n, lowerPhiConvexEnvelopeIter Φ I f n u)) :=
  fun u hu ↦ tendsto_atTop_ciInf (lowerPhiConvexEnvelopeIter_antitone hΦ0 hg₀ hg₀f u hu)
    (bddBelow_range_lowerPhiConvexEnvelopeIter hg₀ hg₀f hu)

/-- General iterative envelope theorem (Theorem 5.7, without monotonicity or subadditivity of
$\Phi$): on a convex set $I$ with $\Phi(0) = 0$, if $f$ admits a $\Phi$-convex minorant on $I$,
then the pointwise limit $f_0(u) = \inf_n f_n(u)$ of `lowerPhiConvexEnvelopeIter Φ I f` is the
largest $\Phi$-convex function $\le f$ on $I$. -/
theorem iInf_lowerPhiConvexEnvelopeIter_isLargest {I : Set ℝ} (hI_conv : Convex ℝ I)
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0) {f g₀ : ℝ → ℝ} (hg₀ : IsPhiConvexOn Φ I g₀)
    (hg₀f : ∀ u ∈ I, g₀ u ≤ f u) :
    IsPhiConvexOn Φ I (fun u ↦ ⨅ n, lowerPhiConvexEnvelopeIter Φ I f n u) ∧
      (∀ u ∈ I, (⨅ n, lowerPhiConvexEnvelopeIter Φ I f n u) ≤ f u) ∧
      (∀ h : ℝ → ℝ, IsPhiConvexOn Φ I h → (∀ u ∈ I, h u ≤ f u) →
        ∀ u ∈ I, h u ≤ ⨅ n, lowerPhiConvexEnvelopeIter Φ I f n u) := by
  let f₀ : ℝ → ℝ := fun u ↦ ⨅ n, lowerPhiConvexEnvelopeIter Φ I f n u
  refine ⟨?_, fun u hu ↦ ?_, fun h hh hhf u hu ↦
    le_ciInf fun n ↦ le_lowerPhiConvexEnvelopeIter_of_minorant hh hhf n u hu⟩
  · rw [isPhiConvexOn_iff]
    intro x hx y hy t ht
    let u : ℝ := t * x + (1 - t) * y
    have hu : u ∈ I := hI_conv hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
    have hstep : ∀ n : ℕ, lowerPhiConvexEnvelopeIter Φ I f (n + 1) u ≤
        t * (lowerPhiConvexEnvelopeIter Φ I f n x + Φ ((1 - t) * |y - x|)) +
          (1 - t) * (lowerPhiConvexEnvelopeIter Φ I f n y + Φ (t * |y - x|)) := by
      intro n
      rw [lowerPhiConvexEnvelopeIter_succ]
      exact lowerPhiConvexEnvelopeReal_le_of_minorant hg₀
        (le_lowerPhiConvexEnvelopeIter_of_minorant hg₀ hg₀f n) hx hy ht rfl hu
    have htend_u : Filter.Tendsto (fun n ↦ lowerPhiConvexEnvelopeIter Φ I f (n + 1) u)
        Filter.atTop (𝓝 (f₀ u)) :=
      (tendsto_lowerPhiConvexEnvelopeIter hΦ0 hg₀ hg₀f u hu).comp (Filter.tendsto_add_atTop_nat 1)
    have htend_x := tendsto_lowerPhiConvexEnvelopeIter hΦ0 hg₀ hg₀f x hx
    have htend_y := tendsto_lowerPhiConvexEnvelopeIter hΦ0 hg₀ hg₀f y hy
    have htend_rhs : Filter.Tendsto
        (fun n ↦ t * (lowerPhiConvexEnvelopeIter Φ I f n x + Φ ((1 - t) * |y - x|)) +
          (1 - t) * (lowerPhiConvexEnvelopeIter Φ I f n y + Φ (t * |y - x|)))
        Filter.atTop
        (𝓝 (t * (f₀ x + Φ ((1 - t) * |y - x|)) + (1 - t) * (f₀ y + Φ (t * |y - x|)))) :=
      ((htend_x.add_const _).const_mul t).add ((htend_y.add_const _).const_mul (1 - t))
    have hlim := le_of_tendsto_of_tendsto htend_u htend_rhs (Filter.Eventually.of_forall hstep)
    rw [abs_sub_comm y x] at hlim
    dsimp only [f₀, u] at hlim ⊢
    linarith
  · exact (ciInf_le (bddBelow_range_lowerPhiConvexEnvelopeIter hg₀ hg₀f hu) 0).trans_eq
      (by simp only [lowerPhiConvexEnvelopeIter_zero])

/-! ### Concrete non-degenerate witnesses on `Set.Ioo (-1 : ℝ) 2` -/

private lemma monotoneOn_powerErrorFun_half_Ioo :
    MonotoneOn (powerErrorFun (1 / 2)) (errorDom (Set.Ioo (-1 : ℝ) 2)) :=
  (monotoneOn_powerErrorFun_of_nonneg (by norm_num)).mono fun _ ht ↦ (mem_errorDom_iff.mp ht).1

private lemma subadditiveOn_powerErrorFun_half_Ioo :
    SubadditiveOn (powerErrorFun (1 / 2)) (errorDom (Set.Ioo (-1 : ℝ) 2)) :=
  (subadditiveOn_powerErrorFun_of_mem_Icc ⟨by norm_num, by norm_num⟩).mono fun _ ht ↦
    (mem_errorDom_iff.mp ht).1

private lemma isPhiConvexOn_zero_powerErrorFun_half_Ioo :
    IsPhiConvexOn (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2) (fun _ ↦ 0) := by
  rw [isPhiConvexOn_iff]
  intro x _ y _ t ht
  have h1 := mul_nonneg ht.1 (powerErrorFun_nonneg (1 / 2) ((1 - t) * |x - y|))
  have h2 := mul_nonneg (sub_nonneg.mpr ht.2) (powerErrorFun_nonneg (1 / 2) (t * |x - y|))
  linarith

/-- On the bounded interval $I = (-1, 2)$, $u \mapsto -\Phi_{1/2}(|u|)$ satisfies
`IsLocalPhiConvexOn` on $I - I = (-3, 3)$ relative to `errorDom I = [0, 3)`. -/
theorem isLocalPhiConvexOn_neg_sqrt_Ioo :
    IsLocalPhiConvexOn (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2)
      (Set.Ioo (-1 : ℝ) 2 - Set.Ioo (-1 : ℝ) 2)
      (fun u ↦ -powerErrorFun (1 / 2) |u|) :=
  isLocalPhiConvexOn_neg_comp_abs isOpen_Ioo (convex_Ioo (-1) 2)
    (isErrorFun_powerErrorFun (Set.Ioo (-1 : ℝ) 2) (1 / 2))
    monotoneOn_powerErrorFun_half_Ioo subadditiveOn_powerErrorFun_half_Ioo

/-- The bump function $x \mapsto 2\cdot\mathbf{1}_{\{0\}}(x)$ on $(-1, 2)$ is not
$\Phi_{1/2}$-convex on $(-1, 2)$. -/
theorem not_isPhiConvexOn_bump_Ioo :
    ¬ IsPhiConvexOn (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2)
        (fun x ↦ if x = 0 then (2 : ℝ) else 0) := by
  intro hf
  have h := isPhiConvexOn_iff.mp hf (-1 / 2) (by norm_num) (1 / 2) (by norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hpow : powerErrorFun (1 / 2) (1 / 2) ≤ 1 := by
    rw [powerErrorFun_of_pos (1 / 2) hpos]
    exact (Real.rpow_le_rpow (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num)).trans_eq
      (Real.one_rpow (1 / 2))
  norm_num at h
  linarith

/-- Instantiating Corollary 5.4 on $(-1, 2)$ with $\Phi = \Phi_{1/2}$: the lower
$\Phi_{1/2}$-convex envelope of the non-$\Phi_{1/2}$-convex bump
$x \mapsto 2\cdot\mathbf{1}_{\{0\}}(x)$ is $\Phi_{1/2}$-convex on $(-1, 2)$. -/
theorem isPhiConvexOn_lowerPhiConvexEnvelopeReal_bump_Ioo :
    IsPhiConvexOn (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2)
      (lowerPhiConvexEnvelopeReal (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2)
        (fun x ↦ if x = 0 then (2 : ℝ) else 0)) :=
  (lowerPhiConvexEnvelopeReal_isLargest_of_monotone_subadditive isOpen_Ioo (convex_Ioo (-1) 2)
    (isZeroErrorFun_powerErrorFun (Set.Ioo (-1 : ℝ) 2) (1 / 2))
    monotoneOn_powerErrorFun_half_Ioo subadditiveOn_powerErrorFun_half_Ioo
    isPhiConvexOn_zero_powerErrorFun_half_Ioo
    (fun x _ ↦ by split_ifs <;> norm_num)).1

/-- On $(-1, 2)$, `lowerPhiConvexEnvelopeReal` of the bump $x \mapsto 2\cdot\mathbf{1}_{\{0\}}(x)$
is nonnegative and strictly smaller than the bump's value $2$ at $0$, witnessing a non-trivial
envelope drop. -/
theorem lowerPhiConvexEnvelopeReal_bump_zero_lt :
    0 ≤ lowerPhiConvexEnvelopeReal (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2)
          (fun x ↦ if x = 0 then (2 : ℝ) else 0) 0 ∧
      lowerPhiConvexEnvelopeReal (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2)
          (fun x ↦ if x = 0 then (2 : ℝ) else 0) 0 < 2 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by norm_num
  have hminor : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, (0 : ℝ) ≤ (if x = 0 then (2 : ℝ) else 0) :=
    fun _ _ ↦ by split_ifs <;> norm_num
  refine ⟨le_lowerPhiConvexEnvelopeReal_of_minorant isPhiConvexOn_zero_powerErrorFun_half_Ioo
    hminor h0_mem, ?_⟩
  have hle := lowerPhiConvexEnvelopeReal_le_of_minorant isPhiConvexOn_zero_powerErrorFun_half_Ioo
    hminor (x := -1 / 2) (y := 1 / 2) (t := 1 / 2) (u := 0)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) h0_mem
  have hpow : powerErrorFun (1 / 2) (1 / 2) ≤ 1 := by
    rw [powerErrorFun_of_pos (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (Real.rpow_le_rpow (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num)).trans_eq
      (Real.one_rpow (1 / 2))
  norm_num at hle
  linarith

/-- Non-degenerate sandwich witness for Corollary 5.6 on $(-1, 2)$ with $\Phi = \Phi_{1/2}$: the
functions $g(x) = -\mathbf{1}_{\{1\}}(x) - \Phi_{1/2}(|x|)$ and
$f(x) = 2\cdot\mathbf{1}_{\{0\}}(x) - \Phi_{1/2}(|x|)$ satisfy the separation inequality
Equation (30) and admit a $\Phi_{1/2}$-convex separator $g \le h \le f$ on $(-1, 2)$. -/
theorem exists_between_isPhiConvexOn_witness :
    ∃ h : ℝ → ℝ,
      IsPhiConvexOn (powerErrorFun (1 / 2)) (Set.Ioo (-1 : ℝ) 2) h ∧
      ∀ u ∈ Set.Ioo (-1 : ℝ) 2,
        (if u = 1 then (-1 : ℝ) else 0) - powerErrorFun (1 / 2) |u| ≤ h u ∧
          h u ≤ (if u = 0 then (2 : ℝ) else 0) - powerErrorFun (1 / 2) |u| := by
  let I := Set.Ioo (-1 : ℝ) 2
  let Φ := powerErrorFun (1 / 2)
  let h₀ : ℝ → ℝ := fun u ↦ -Φ |u|
  have hh₀ : IsPhiConvexOn Φ I h₀ := by
    rw [isPhiConvexOn_iff]
    intro x hx y hy t ht
    exact isPhiConvexOn_iff.mp
      (isPhiConvexOn_neg_powerErrorFun_abs (p := 1 / 2) ⟨by norm_num, by norm_num⟩)
      x (Set.mem_univ x) y (Set.mem_univ y) t ht
  have hsep := exists_between_isPhiConvexOn_imp (convex_Ioo (-1) 2) hh₀
    (g := fun u ↦ (if u = 1 then (-1 : ℝ) else 0) - Φ |u|)
    (f := fun u ↦ (if u = 0 then (2 : ℝ) else 0) - Φ |u|)
    (fun u _ ↦ ⟨by dsimp only [h₀]; split_ifs <;> linarith,
      by dsimp only [h₀]; split_ifs <;> linarith⟩)
  exact (exists_between_isPhiConvexOn_iff_of_monotone_subadditive isOpen_Ioo (convex_Ioo (-1) 2)
    (isZeroErrorFun_powerErrorFun I (1 / 2))
    monotoneOn_powerErrorFun_half_Ioo subadditiveOn_powerErrorFun_half_Ioo).mpr hsep

/-- No classically convex function separates the pair $(g, f)$ of
`exists_between_isPhiConvexOn_witness` on $(-1, 2)$, confirming that the separator in Theorem 5.5
is genuinely $\Phi_{1/2}$-convex rather than classically convex. -/
theorem not_exists_between_convexOn_witness :
    ¬ ∃ h : ℝ → ℝ,
        ConvexOn ℝ (Set.Ioo (-1 : ℝ) 2) h ∧
        ∀ u ∈ Set.Ioo (-1 : ℝ) 2,
          (if u = 1 then (-1 : ℝ) else 0) - powerErrorFun (1 / 2) |u| ≤ h u ∧
            h u ≤ (if u = 0 then (2 : ℝ) else 0) - powerErrorFun (1 / 2) |u| := by
  rintro ⟨h, hcvx, hghf⟩
  have hm : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by norm_num
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by norm_num
  have h_zero : 0 ≤ h 0 := by
    have hlow := (hghf 0 h0).1
    norm_num [powerErrorFun_zero] at hlow
    exact hlow
  have h_neg : h (-1 / 2) ≤ -powerErrorFun (1 / 2) (1 / 2) := by
    have hup := (hghf (-1 / 2) hm).2
    norm_num at hup ⊢
    exact hup
  have h_pos : h (1 / 2) ≤ -powerErrorFun (1 / 2) (1 / 2) := by
    have hup := (hghf (1 / 2) hp).2
    norm_num at hup
    exact hup
  have hmid := @hcvx.2 (-1 / 2) hm (1 / 2) hp (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hmid ⊢
  norm_num at h_neg
  have hpow_pos : 0 < powerErrorFun (1 / 2) (1 / 2) := by
    rw [powerErrorFun_of_pos (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.rpow_pos_of_pos (by norm_num) (1 / 2)
  linarith

/-- Concrete bounded-interval counterexample to global $\Phi$-convexity on $I - I$ in Lemma 5.2
when $\Phi$ is only constrained on `errorDom I`: on $I = (-1, 2)$ (`errorDom I = [0, 3)`),
$\Phi(t) = t\cdot\mathbf{1}_{[0, 3)}(t)$ belongs to $\mathscr{E}_0(I)$ and is nondecreasing and
subadditive on `errorDom I`, yet $u \mapsto -\Phi(|u|)$ is not $\Phi$-convex on $I - I = (-3, 3)$
because $(1 - t)|x - y| = 3 \notin [0, 3)$ at $x = -2$, $y = 2$, $t = 1/4$. -/
theorem not_isPhiConvexOn_neg_comp_abs_Ioo_counterexample :
    ∃ Φ : ℝ → ℝ,
      IsZeroErrorFun (Set.Ioo (-1 : ℝ) 2) Φ ∧
      MonotoneOn Φ (errorDom (Set.Ioo (-1 : ℝ) 2)) ∧
      SubadditiveOn Φ (errorDom (Set.Ioo (-1 : ℝ) 2)) ∧
      ¬ IsPhiConvexOn Φ (Set.Ioo (-1 : ℝ) 2 - Set.Ioo (-1 : ℝ) 2) (fun u ↦ -Φ |u|) := by
  let I := Set.Ioo (-1 : ℝ) 2
  let Φ : ℝ → ℝ := fun t ↦ if 0 ≤ t ∧ t < 3 then t else 0
  have hΦ_eq : ∀ t ∈ errorDom I, Φ t = t := by
    intro t ht
    rw [errorDom_Ioo] at ht
    have ht3 : 0 ≤ t ∧ t < 3 := ⟨ht.1, by linarith [ht.2]⟩
    exact ite_eq_left ht3
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · refine isZeroErrorFun_iff.mpr ⟨isErrorFun_iff.mpr fun t ht ↦ ?_, by norm_num [Φ]⟩
    rw [hΦ_eq t ht]
    exact (mem_errorDom_iff.mp ht).1
  · intro x hx y hy hxy
    rw [hΦ_eq x hx, hΦ_eq y hy]
    exact hxy
  · refine subadditiveOn_iff.mpr fun x hx y hy hxy ↦ ?_
    rw [hΦ_eq x hx, hΦ_eq y hy, hΦ_eq (x + y) hxy]
  · intro hcvx
    have hm2 : (-2 : ℝ) ∈ I - I := by
      rw [show (-2 : ℝ) = (-1 / 2) - (3 / 2) by norm_num]
      exact Set.sub_mem_sub (by norm_num [I]) (by norm_num [I])
    have hp2 : (2 : ℝ) ∈ I - I := by
      rw [show (2 : ℝ) = (3 / 2) - (-1 / 2) by norm_num]
      exact Set.sub_mem_sub (by norm_num [I]) (by norm_num [I])
    have h := isPhiConvexOn_iff.mp hcvx (-2) hm2 2 hp2 (1 / 4) ⟨by norm_num, by norm_num⟩
    norm_num [Φ] at h

end Papers.arxiv_2012_12066

end
