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

import Mathlib.Analysis.Convex.Combination
import Papers.arxiv_2012_12066.Basic

/-!
# Section 3: Characterizations of $\Phi$-Convex and $\Phi$-Affine Functions

Characterization theorems for $\Phi$-convex and $\Phi$-affine functions on open real intervals
and approximate monotonicity and approximate Hölder regularity of their slope functions,
formalizing Section 3 of Angshuman R. Goswami and Zsolt Páles, *On approximately convex and affine
functions* (`arXiv:2012.12066v1`, 2020-12-22).

## Main declarations

- **Characterizations of $\Phi$-convex functions**:
  - `Papers.arxiv_2012_12066.IsPhiConvexOn.secant_le`
  - `Papers.arxiv_2012_12066.IsPhiConvexOn.exists_isPhiSlopeOn_of_secant`
  - `Papers.arxiv_2012_12066.IsPhiSlopeOn.le_sum_convexComb`
  - `Papers.arxiv_2012_12066.IsPhiSlopeOn.isPhiConvexOn`
  - `Papers.arxiv_2012_12066.isPhiConvexOn_of_convexComb`
  - `Papers.arxiv_2012_12066.isPhiConvexOn_tfae`
- **Characterizations of $\Phi$-affine functions**:
  - `Papers.arxiv_2012_12066.IsPhiAffineOn.secant_le`
  - `Papers.arxiv_2012_12066.isPhiAffineOn_of_convexComb`
  - `Papers.arxiv_2012_12066.isPhiAffineOn_tfae_general`
  - `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn.isPhiAffineOn`
  - `Papers.arxiv_2012_12066.isPhiAffineOn_exists_isAbsPhiSlopeOn_of_monotoneOn`
  - `Papers.arxiv_2012_12066.isPhiAffineOn_tfae`
- **Approximate monotonicity and Hölder regularity of slope functions**:
  - `Papers.arxiv_2012_12066.IsPhiSlopeOn.isPhiMonotoneOn_phiStar`
  - `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn.isPhiHolderOn_phiStar`
  - `Papers.arxiv_2012_12066.IsPhiAffineOn.exists_isAbsPhiSlopeOn_and_isPhiHolderOn_phiStar`
- **Concrete non-degenerate witnesses**:
  - `Papers.arxiv_2012_12066.isAbsPhiSlopeOn_sq_Ioo`,
    `Papers.arxiv_2012_12066.isPhiHolderOn_phiStar_sq_Ioo`,
    `Papers.arxiv_2012_12066.isPhiMonotoneOn_phiStar_sq_Ioo`,
    `Papers.arxiv_2012_12066.isAbsPhiSlopeOn_neg_sq_Ioo`,
    `Papers.arxiv_2012_12066.isPhiMonotoneOn_phiStar_neg_sq_Ioo`,
    `Papers.arxiv_2012_12066.not_monotoneOn_neg_two_mul_Ioo`,
    `Papers.arxiv_2012_12066.monotoneOn_sq_errorDom_Ioo`,
    `Papers.arxiv_2012_12066.isErrorFun_sq_Ioo`,
    `Papers.arxiv_2012_12066.convexComb_abs_sq_Ioo`

## Source correspondence

- Section 3, Theorem 3.1: `Papers.arxiv_2012_12066.IsPhiConvexOn.secant_le`,
  `Papers.arxiv_2012_12066.IsPhiConvexOn.exists_isPhiSlopeOn_of_secant`,
  `Papers.arxiv_2012_12066.IsPhiSlopeOn.le_sum_convexComb`,
  `Papers.arxiv_2012_12066.IsPhiSlopeOn.isPhiConvexOn`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_of_convexComb`,
  `Papers.arxiv_2012_12066.isPhiConvexOn_tfae`.
- Section 3, Theorem 3.2: `Papers.arxiv_2012_12066.isPhiAffineOn_tfae_general`,
  `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn.isPhiAffineOn`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_exists_isAbsPhiSlopeOn_of_monotoneOn`,
  `Papers.arxiv_2012_12066.isPhiAffineOn_tfae`.
- Section 3, Proposition 3.3: `Papers.arxiv_2012_12066.IsPhiSlopeOn.isPhiMonotoneOn_phiStar`.
- Section 3, Proposition 3.4 (with the preceding summary and proof):
  `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn.isPhiHolderOn_phiStar`,
  `Papers.arxiv_2012_12066.IsPhiAffineOn.exists_isAbsPhiSlopeOn_and_isPhiHolderOn_phiStar`.

## Formalization Notes

- In Proposition 3.4 (line 476 of `main.tex`), the statement reads "$\Phi$-slope function" and
  "$\Phi^*$-monotone", whereas the introductory sentence (line 454) and the proof (lines 478–491)
  assume an absolute $\Phi$-slope function and conclude that it is $\Phi^*$-Hölder. In addition,
  line 488 omits the factor of $2$ in $\Phi(|x - y|) + \Phi(|y - x|) = 2\Phi(|y - x|)$, which is
  the factor appearing in $\Phi^*(t) = 2\Phi(t)/t$ (`Papers.arxiv_2012_12066.phiStar`).
  `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn.isPhiHolderOn_phiStar` formalizes the intended
  $\Phi^*$-Hölder conclusion for absolute $\Phi$-slope functions.
- In the proof of Theorem 3.2, Equation (18) (line 410) prints $x_1$ on both sides while the
  surrounding text (lines 408 and 414) proves the bound for arbitrary $x_1, x_2 < u$ as formalized.
-/

public section

namespace Papers.arxiv_2012_12066

/-! ### Characterizations of $\Phi$-convex functions -/

/-- Secant-slope comparison for $\Phi$-convex functions: for $x < u < y$ in $I$, the left
$\Phi$-modified difference quotient at $u$ is bounded above by the right $\Phi$-modified difference
quotient at $u$. -/
theorem IsPhiConvexOn.secant_le {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiConvexOn Φ I f) :
    ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
      (f u - f x - Φ (u - x)) / (u - x) ≤ (f y - f u + Φ (y - u)) / (y - u) := by
  intro x hx u hu y hy hxu huy
  have hux : 0 < u - x := sub_pos.mpr hxu
  have hyu : 0 < y - u := sub_pos.mpr huy
  have hyx : 0 < y - x := by linarith
  let t : ℝ := (y - u) / (y - x)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hyu.le hyx.le, (div_le_one hyx).mpr (by linarith)⟩
  have hcomb : t * x + (1 - t) * y = u := by
    dsimp only [t]
    field_simp [hyx.ne']
    ring
  have habs : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos hyx]
  have h1t : (1 - t) * (y - x) = u - x := by
    dsimp only [t]
    field_simp [hyx.ne']
    ring
  have ht' : t * (y - x) = y - u := by
    dsimp only [t]
    field_simp [hyx.ne']
  have hcvx := (isPhiConvexOn_iff.mp hf) x hx y hy t ht
  rw [hcomb, habs, h1t, ht'] at hcvx
  have hmul : (y - x) * f u ≤ (y - x) *
      (t * f x + (1 - t) * f y + t * Φ (u - x) + (1 - t) * Φ (y - u)) :=
    mul_le_mul_of_nonneg_left hcvx hyx.le
  have hrhs : (y - x) * (t * f x + (1 - t) * f y + t * Φ (u - x) + (1 - t) * Φ (y - u)) =
      (y - u) * f x + (u - x) * f y + (y - u) * Φ (u - x) + (u - x) * Φ (y - u) := by
    dsimp only [t]
    field_simp [hyx.ne']
    ring
  rw [hrhs] at hmul
  rw [div_le_div_iff₀ hux hyu]
  linarith

/-- On an open set $I \subseteq \mathbb{R}$, if $\Phi$ is an error function on $I$ and $f$ satisfies
the $\Phi$-modified secant-slope inequality for all triples $x < u < y$ in $I$, then $f$ admits a
$\Phi$-slope function on $I$. -/
theorem IsPhiConvexOn.exists_isPhiSlopeOn_of_secant {I : Set ℝ} (hI_open : IsOpen I)
    {Φ f : ℝ → ℝ}
    (hsec : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
      (f u - f x - Φ (u - x)) / (u - x) ≤ (f y - f u + Φ (y - u)) / (y - u))
    (hΦ : IsErrorFun I Φ) :
    ∃ φ : ℝ → ℝ, IsPhiSlopeOn Φ I f φ := by
  let S : ℝ → Set ℝ := fun u ↦
    {z : ℝ | ∃ x ∈ I, x < u ∧ z = (f u - f x - Φ (u - x)) / (u - x)}
  refine ⟨fun u ↦ sSup (S u), ?_⟩
  rw [isPhiSlopeOn_iff]
  intro x hx u hu
  obtain ⟨⟨x₀, hx₀, hx₀u⟩, ⟨y₀, hy₀, huy₀⟩⟩ := exists_lt_and_gt_of_mem hI_open hu
  have hne : (S u).Nonempty := ⟨_, x₀, hx₀, hx₀u, rfl⟩
  have hbdd : BddAbove (S u) := by
    refine ⟨(f y₀ - f u + Φ (y₀ - u)) / (y₀ - u), ?_⟩
    rintro _ ⟨x', hx', hx'u, rfl⟩
    exact hsec x' hx' u hu y₀ hy₀ hx'u huy₀
  rcases lt_trichotomy x u with hxu | rfl | hux
  · have hux_pos : 0 < u - x := sub_pos.mpr hxu
    have hle : (f u - f x - Φ (u - x)) / (u - x) ≤ sSup (S u) :=
      le_csSup hbdd ⟨x, hx, hxu, rfl⟩
    rw [div_le_iff₀ hux_pos] at hle
    rw [abs_of_pos hux_pos]
    linarith
  · have h0 : 0 ≤ Φ 0 := isErrorFun_iff.mp hΦ 0 (zero_mem_errorDom ⟨x, hx⟩ hI_open)
    simp only [sub_self, zero_mul, add_zero, abs_zero]
    linarith
  · have hxu_pos : 0 < x - u := sub_pos.mpr hux
    have hle : sSup (S u) ≤ (f x - f u + Φ (x - u)) / (x - u) := by
      refine csSup_le hne ?_
      rintro _ ⟨x', hx', hx'u, rfl⟩
      exact hsec x' hx' u hu x hx hx'u hux
    rw [le_div_iff₀ hxu_pos] at hle
    rw [abs_sub_comm, abs_of_pos hxu_pos]
    linarith

/-- On a convex set $I \subseteq \mathbb{R}$, every function $f$ admitting a $\Phi$-slope function
satisfies Jensen's finite convex-combination inequality with error $\Phi$. -/
theorem IsPhiSlopeOn.le_sum_convexComb {I : Set ℝ} (hI_conv : Convex ℝ I)
    {Φ f φ : ℝ → ℝ} (hφ : IsPhiSlopeOn Φ I f φ) :
    ∀ (n : ℕ) (x t : Fin n → ℝ), (∀ i, x i ∈ I) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
      f (∑ i, t i * x i) ≤ ∑ i, t i * (f (x i) + Φ |(∑ j, t j * x j) - x i|) := by
  intro n x t hx ht₀ ht₁
  let u : ℝ := ∑ j, t j * x j
  have hu : u ∈ I := by
    simpa [u, smul_eq_mul] using Convex.sum_mem hI_conv (fun i _ ↦ ht₀ i) ht₁ (fun i _ ↦ hx i)
  have hsum : ∑ i : Fin n, t i * (f u + (x i - u) * φ u) ≤
      ∑ i : Fin n, t i * (f (x i) + Φ |u - x i|) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (isPhiSlopeOn_iff.mp hφ (x i) (hx i) u hu) (ht₀ i)
  have hlhs : ∑ i : Fin n, t i * (f u + (x i - u) * φ u) = f u := by
    have hsplit : ∑ i : Fin n, t i * (f u + (x i - u) * φ u) =
        ∑ i : Fin n, (t i * f u + (t i * x i) * φ u - t i * (u * φ u)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.sum_mul, ht₁]
    dsimp only [u]
    ring
  exact hlhs ▸ hsum

/-- Jensen's finite convex-combination inequality with error $\Phi$ implies $\Phi$-convexity on
$I$. -/
theorem isPhiConvexOn_of_convexComb {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hcomb : ∀ (n : ℕ) (x t : Fin n → ℝ), (∀ i, x i ∈ I) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
      f (∑ i, t i * x i) ≤ ∑ i, t i * (f (x i) + Φ |(∑ j, t j * x j) - x i|)) :
    IsPhiConvexOn Φ I f := by
  rw [isPhiConvexOn_iff]
  intro x hx y hy t ht
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h := hcomb 2 ![x, y] ![t, 1 - t] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
    (Fin.forall_fin_two.mpr ⟨ht.1, ht'⟩) (by simp [Fin.sum_univ_two])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have habs1 : |t * x + (1 - t) * y - x| = (1 - t) * |x - y| := by
    rw [show t * x + (1 - t) * y - x = -(1 - t) * (x - y) by ring, abs_mul, abs_neg,
      abs_of_nonneg ht']
  have habs2 : |t * x + (1 - t) * y - y| = t * |x - y| := by
    rw [show t * x + (1 - t) * y - y = t * (x - y) by ring, abs_mul, abs_of_nonneg ht.1]
  rw [habs1, habs2] at h
  linarith

/-- On a convex set $I \subseteq \mathbb{R}$, every function $f$ admitting a $\Phi$-slope function
is $\Phi$-convex on $I$. -/
theorem IsPhiSlopeOn.isPhiConvexOn {I : Set ℝ} (hI_conv : Convex ℝ I)
    {Φ f φ : ℝ → ℝ} (hφ : IsPhiSlopeOn Φ I f φ) : IsPhiConvexOn Φ I f :=
  isPhiConvexOn_of_convexComb (hφ.le_sum_convexComb hI_conv)

/-- Four-way characterization of $\Phi$-convex functions on an open convex set $I \subseteq
\mathbb{R}$ for an error function $\Phi$ on $I$: $\Phi$-convexity, the $\Phi$-modified secant
inequality, existence of a $\Phi$-slope function, and Jensen's finite convex-combination
inequality. -/
theorem isPhiConvexOn_tfae {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) {f : ℝ → ℝ} :
    List.TFAE [
      IsPhiConvexOn Φ I f,
      ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
        (f u - f x - Φ (u - x)) / (u - x) ≤ (f y - f u + Φ (y - u)) / (y - u),
      ∃ φ : ℝ → ℝ, IsPhiSlopeOn Φ I f φ,
      ∀ (n : ℕ) (x t : Fin n → ℝ), (∀ i, x i ∈ I) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
        f (∑ i, t i * x i) ≤ ∑ i, t i * (f (x i) + Φ |(∑ j, t j * x j) - x i|)
    ] := by
  tfae_have 1 → 2 := fun hf ↦ hf.secant_le
  tfae_have 2 → 3 := fun hsec ↦ IsPhiConvexOn.exists_isPhiSlopeOn_of_secant hI_open hsec hΦ
  tfae_have 3 → 4 := fun ⟨_, hφ⟩ ↦ hφ.le_sum_convexComb hI_conv
  tfae_have 4 → 1 := isPhiConvexOn_of_convexComb
  tfae_finish

/-! ### Characterizations of $\Phi$-affine functions -/

private lemma abs_secant_sub_iff_and_neg (Φ f : ℝ → ℝ) (x u y : ℝ) :
    |(f u - f x) / (u - x) - (f y - f u) / (y - u)| ≤
        Φ (u - x) / (u - x) + Φ (y - u) / (y - u) ↔
      (f u - f x - Φ (u - x)) / (u - x) ≤ (f y - f u + Φ (y - u)) / (y - u) ∧
        ((-f) u - (-f) x - Φ (u - x)) / (u - x) ≤
          ((-f) y - (-f) u + Φ (y - u)) / (y - u) := by
  rw [abs_le]
  simp only [Pi.neg_apply]
  have h1 : (f u - f x - Φ (u - x)) / (u - x) =
      (f u - f x) / (u - x) - Φ (u - x) / (u - x) := by ring
  have h2 : (f y - f u + Φ (y - u)) / (y - u) =
      (f y - f u) / (y - u) + Φ (y - u) / (y - u) := by ring
  have h3 : (-f u - -f x - Φ (u - x)) / (u - x) =
      -((f u - f x) / (u - x)) - Φ (u - x) / (u - x) := by ring
  have h4 : (-f y - -f u + Φ (y - u)) / (y - u) =
      -((f y - f u) / (y - u)) + Φ (y - u) / (y - u) := by ring
  rw [h1, h2, h3, h4]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

private lemma abs_convexComb_iff_and_neg (Φ f : ℝ → ℝ) {n : ℕ} (x t : Fin n → ℝ) :
    |f (∑ i, t i * x i) - ∑ i, t i * f (x i)| ≤
        ∑ i, t i * Φ |(∑ j, t j * x j) - x i| ↔
      f (∑ i, t i * x i) ≤ ∑ i, t i * (f (x i) + Φ |(∑ j, t j * x j) - x i|) ∧
        (-f) (∑ i, t i * x i) ≤
          ∑ i, t i * ((-f) (x i) + Φ |(∑ j, t j * x j) - x i|) := by
  rw [abs_le]
  simp only [Pi.neg_apply, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Secant-slope comparison for $\Phi$-affine functions: for $x < u < y$ in $I$, the difference
between the left and right difference quotients at $u$ is bounded in absolute value by the sum of
the normalized error terms. -/
theorem IsPhiAffineOn.secant_le {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPhiAffineOn Φ I f) :
    ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
      |(f u - f x) / (u - x) - (f y - f u) / (y - u)| ≤
        Φ (u - x) / (u - x) + Φ (y - u) / (y - u) := by
  intro x hx u hu y hy hxu huy
  obtain ⟨hf_cvx, hnf_cvx⟩ := isPhiAffineOn_iff_isPhiConvexOn_and_neg.mp hf
  exact (abs_secant_sub_iff_and_neg Φ f x u y).mpr
    ⟨hf_cvx.secant_le x hx u hu y hy hxu huy, hnf_cvx.secant_le x hx u hu y hy hxu huy⟩

/-- Jensen's finite convex-combination absolute-error inequality implies $\Phi$-affinity on $I$. -/
theorem isPhiAffineOn_of_convexComb {Φ : ℝ → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hcomb : ∀ (n : ℕ) (x t : Fin n → ℝ), (∀ i, x i ∈ I) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
      |f (∑ i, t i * x i) - ∑ i, t i * f (x i)| ≤ ∑ i, t i * Φ |(∑ j, t j * x j) - x i|) :
    IsPhiAffineOn Φ I f := by
  rw [isPhiAffineOn_iff_isPhiConvexOn_and_neg]
  refine ⟨isPhiConvexOn_of_convexComb fun n x t hx ht₀ ht₁ ↦ ?_,
      isPhiConvexOn_of_convexComb fun n x t hx ht₀ ht₁ ↦ ?_⟩
  · exact ((abs_convexComb_iff_and_neg Φ f x t).mp (hcomb n x t hx ht₀ ht₁)).1
  · exact ((abs_convexComb_iff_and_neg Φ f x t).mp (hcomb n x t hx ht₀ ht₁)).2

/-- Equivalence of $\Phi$-affinity, the absolute secant-slope bound, and Jensen's finite
convex-combination absolute-error inequality on an open convex set $I \subseteq \mathbb{R}$
for an arbitrary error function $\Phi$ on $I$ (without requiring monotonicity of $\Phi$). -/
theorem isPhiAffineOn_tfae_general {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) {f : ℝ → ℝ} :
    List.TFAE [
      IsPhiAffineOn Φ I f,
      ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
        |(f u - f x) / (u - x) - (f y - f u) / (y - u)| ≤
          Φ (u - x) / (u - x) + Φ (y - u) / (y - u),
      ∀ (n : ℕ) (x t : Fin n → ℝ), (∀ i, x i ∈ I) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
        |f (∑ i, t i * x i) - ∑ i, t i * f (x i)| ≤ ∑ i, t i * Φ |(∑ j, t j * x j) - x i|
    ] := by
  have htfae_f := isPhiConvexOn_tfae hI_open hI_conv hΦ (f := f)
  have htfae_nf := isPhiConvexOn_tfae hI_open hI_conv hΦ (f := -f)
  tfae_have 1 ↔ 2 := by
    rw [isPhiAffineOn_iff_isPhiConvexOn_and_neg]
    simp only [abs_secant_sub_iff_and_neg, forall_and]
    exact and_congr (htfae_f.out 1 2) (htfae_nf.out 1 2)
  tfae_have 1 ↔ 3 := by
    rw [isPhiAffineOn_iff_isPhiConvexOn_and_neg]
    simp only [abs_convexComb_iff_and_neg, forall_and]
    exact and_congr (htfae_f.out 1 4) (htfae_nf.out 1 4)
  tfae_finish

/-- On a convex set $I \subseteq \mathbb{R}$, every function $f$ admitting an absolute $\Phi$-slope
function is $\Phi$-affine on $I$. -/
theorem IsAbsPhiSlopeOn.isPhiAffineOn {I : Set ℝ} (hI_conv : Convex ℝ I)
    {Φ f φ : ℝ → ℝ} (hφ : IsAbsPhiSlopeOn Φ I f φ) : IsPhiAffineOn Φ I f := by
  rw [isPhiAffineOn_iff_isPhiConvexOn_and_neg]
  have h := isAbsPhiSlopeOn_iff_isPhiSlopeOn_and_neg.mp hφ
  exact ⟨h.1.isPhiConvexOn hI_conv, h.2.isPhiConvexOn hI_conv⟩

private lemma abs_secant_sub_left_le {I : Set ℝ} (hI_open : IsOpen I) {Φ : ℝ → ℝ}
    (hΦ : IsErrorFun I Φ) (hΦ_mono : MonotoneOn Φ (errorDom I)) {f : ℝ → ℝ}
    (hsec : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
      |(f u - f x) / (u - x) - (f y - f u) / (y - u)| ≤
        Φ (u - x) / (u - x) + Φ (y - u) / (y - u))
    {a b u : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hu : u ∈ I) (hab : a < b) (hbu : b < u) :
    |(f u - f a) / (u - a) - (f u - f b) / (u - b)| ≤
      Φ (u - a) / (u - a) + Φ (u - b) / (u - b) := by
  have hau : a < u := hab.trans hbu
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hua_pos : 0 < u - a := sub_pos.mpr hau
  have hub_pos : 0 < u - b := sub_pos.mpr hbu
  have hid : (f u - f a) / (u - a) - (f u - f b) / (u - b) =
      ((b - a) / (u - a)) * ((f b - f a) / (b - a) - (f u - f b) / (u - b)) := by
    field_simp [hua_pos.ne', hub_pos.ne', hba_pos.ne']
    ring
  have hcoef_pos : 0 < (b - a) / (u - a) := div_pos hba_pos hua_pos
  have hcoef_le : (b - a) / (u - a) ≤ 1 := (div_le_one hua_pos).mpr (by linarith)
  have hba_err : b - a ∈ errorDom I := sub_mem_errorDom_of_mem hI_open ha hb hab.le
  have hua_err : u - a ∈ errorDom I := sub_mem_errorDom_of_mem hI_open ha hu hau.le
  have hub_err : u - b ∈ errorDom I := sub_mem_errorDom_of_mem hI_open hb hu hbu.le
  have hΦ_ba_le : Φ (b - a) ≤ Φ (u - a) := hΦ_mono hba_err hua_err (by linarith)
  have hΦ_ub_nn : 0 ≤ Φ (u - b) := isErrorFun_iff.mp hΦ _ hub_err
  calc
    |(f u - f a) / (u - a) - (f u - f b) / (u - b)|
        = ((b - a) / (u - a)) * |(f b - f a) / (b - a) - (f u - f b) / (u - b)| := by
          rw [hid, abs_mul, abs_of_pos hcoef_pos]
    _ ≤ ((b - a) / (u - a)) * (Φ (b - a) / (b - a) + Φ (u - b) / (u - b)) :=
          mul_le_mul_of_nonneg_left (hsec a ha b hb u hu hab hbu) hcoef_pos.le
    _ = Φ (b - a) / (u - a) + ((b - a) / (u - a)) * (Φ (u - b) / (u - b)) := by
          field_simp [hua_pos.ne', hba_pos.ne', hub_pos.ne']
    _ ≤ Φ (u - a) / (u - a) + 1 * (Φ (u - b) / (u - b)) :=
          add_le_add (div_le_div_of_nonneg_right hΦ_ba_le hua_pos.le)
            (mul_le_mul_of_nonneg_right hcoef_le (div_nonneg hΦ_ub_nn hub_pos.le))
    _ = Φ (u - a) / (u - a) + Φ (u - b) / (u - b) := by rw [one_mul]

private lemma abs_secant_sub_right_le {I : Set ℝ} (hI_open : IsOpen I) {Φ : ℝ → ℝ}
    (hΦ : IsErrorFun I Φ) (hΦ_mono : MonotoneOn Φ (errorDom I)) {f : ℝ → ℝ}
    (hsec : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
      |(f u - f x) / (u - x) - (f y - f u) / (y - u)| ≤
        Φ (u - x) / (u - x) + Φ (y - u) / (y - u))
    {u a b : ℝ} (hu : u ∈ I) (ha : a ∈ I) (hb : b ∈ I) (hua : u < a) (hab : a < b) :
    |(f a - f u) / (a - u) - (f b - f u) / (b - u)| ≤
      Φ (a - u) / (a - u) + Φ (b - u) / (b - u) := by
  have hub : u < b := hua.trans hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hau_pos : 0 < a - u := sub_pos.mpr hua
  have hbu_pos : 0 < b - u := sub_pos.mpr hub
  have hid : (f a - f u) / (a - u) - (f b - f u) / (b - u) =
      ((b - a) / (b - u)) * ((f a - f u) / (a - u) - (f b - f a) / (b - a)) := by
    field_simp [hau_pos.ne', hbu_pos.ne', hba_pos.ne']
    ring
  have hcoef_pos : 0 < (b - a) / (b - u) := div_pos hba_pos hbu_pos
  have hcoef_le : (b - a) / (b - u) ≤ 1 := (div_le_one hbu_pos).mpr (by linarith)
  have hba_err : b - a ∈ errorDom I := sub_mem_errorDom_of_mem hI_open ha hb hab.le
  have hbu_err : b - u ∈ errorDom I := sub_mem_errorDom_of_mem hI_open hu hb hub.le
  have hau_err : a - u ∈ errorDom I := sub_mem_errorDom_of_mem hI_open hu ha hua.le
  have hΦ_ba_le : Φ (b - a) ≤ Φ (b - u) := hΦ_mono hba_err hbu_err (by linarith)
  have hΦ_au_nn : 0 ≤ Φ (a - u) := isErrorFun_iff.mp hΦ _ hau_err
  calc
    |(f a - f u) / (a - u) - (f b - f u) / (b - u)|
        = ((b - a) / (b - u)) * |(f a - f u) / (a - u) - (f b - f a) / (b - a)| := by
          rw [hid, abs_mul, abs_of_pos hcoef_pos]
    _ ≤ ((b - a) / (b - u)) * (Φ (a - u) / (a - u) + Φ (b - a) / (b - a)) :=
          mul_le_mul_of_nonneg_left (hsec u hu a ha b hb hua hab) hcoef_pos.le
    _ = ((b - a) / (b - u)) * (Φ (a - u) / (a - u)) + Φ (b - a) / (b - u) := by
          field_simp [hbu_pos.ne', hau_pos.ne', hba_pos.ne']
    _ ≤ 1 * (Φ (a - u) / (a - u)) + Φ (b - u) / (b - u) :=
          add_le_add (mul_le_mul_of_nonneg_right hcoef_le (div_nonneg hΦ_au_nn hau_pos.le))
            (div_le_div_of_nonneg_right hΦ_ba_le hbu_pos.le)
    _ = Φ (a - u) / (a - u) + Φ (b - u) / (b - u) := by rw [one_mul]

private lemma secant_left_le_right_of_abs {a b d₁ d₂ e₁ e₂ : ℝ}
    (h : |a / d₁ - b / d₂| ≤ e₁ / d₁ + e₂ / d₂) :
    (a - e₁) / d₁ ≤ (b + e₂) / d₂ := by
  have h' := (le_abs_self _).trans h
  rw [sub_div, add_div]
  linarith

/-- On an open set $I \subseteq \mathbb{R}$, if $\Phi$ is an error function that is monotone
increasing on `errorDom I` and $f$ satisfies the absolute secant-slope inequality for all triples
$x < u < y$ in $I$, then $f$ admits an absolute $\Phi$-slope function on $I$. -/
theorem isPhiAffineOn_exists_isAbsPhiSlopeOn_of_monotoneOn {I : Set ℝ} (hI_open : IsOpen I)
    {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) (hΦ_mono : MonotoneOn Φ (errorDom I)) {f : ℝ → ℝ}
    (hsec : ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
      |(f u - f x) / (u - x) - (f y - f u) / (y - u)| ≤
        Φ (u - x) / (u - x) + Φ (y - u) / (y - u)) :
    ∃ φ : ℝ → ℝ, IsAbsPhiSlopeOn Φ I f φ := by
  let S₁ : ℝ → Set ℝ := fun u ↦
    {z : ℝ | ∃ x ∈ I, x < u ∧ z = (f u - f x - Φ (u - x)) / (u - x)}
  let S₂ : ℝ → Set ℝ := fun u ↦
    {z : ℝ | ∃ y ∈ I, u < y ∧ z = (f y - f u - Φ (y - u)) / (y - u)}
  let φ : ℝ → ℝ := fun u ↦ max (sSup (S₁ u)) (sSup (S₂ u))
  refine ⟨φ, ?_⟩
  rw [isAbsPhiSlopeOn_iff]
  intro x hx u hu
  obtain ⟨⟨x₀, hx₀, hx₀u⟩, ⟨y₀, hy₀, huy₀⟩⟩ := exists_lt_and_gt_of_mem hI_open hu
  have hS₁_ne : (S₁ u).Nonempty := ⟨_, x₀, hx₀, hx₀u, rfl⟩
  have hS₂_ne : (S₂ u).Nonempty := ⟨_, y₀, hy₀, huy₀, rfl⟩
  have hup_left : ∀ x' ∈ I, x' < u →
      (∀ z ∈ S₁ u, z ≤ (f u - f x' + Φ (u - x')) / (u - x')) ∧
      (∀ z ∈ S₂ u, z ≤ (f u - f x' + Φ (u - x')) / (u - x')) := by
    intro x' hx' hx'u
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, hau, rfl⟩
      rcases lt_trichotomy a x' with hax' | rfl | hx'a
      · exact secant_left_le_right_of_abs
          (abs_secant_sub_left_le hI_open hΦ hΦ_mono hsec ha hx' hu hax' hx'u)
      · have hΦ_nn : 0 ≤ Φ (u - a) :=
          isErrorFun_iff.mp hΦ _ (sub_mem_errorDom_of_mem hI_open ha hu hau.le)
        exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hau).le
      · refine secant_left_le_right_of_abs ?_
        rw [abs_sub_comm, add_comm (Φ (u - a) / (u - a))]
        exact abs_secant_sub_left_le hI_open hΦ hΦ_mono hsec hx' ha hu hx'a hau
    · rintro _ ⟨y, hy, huy, rfl⟩
      have h := (abs_secant_sub_iff_and_neg Φ f x' u y).mp (hsec x' hx' u hu y hy hx'u huy)
      have hneg := h.2
      simp only [Pi.neg_apply] at hneg
      have h1 : (f y - f u - Φ (y - u)) / (y - u) =
          -((-f y - -f u + Φ (y - u)) / (y - u)) := by ring
      have h2 : (f u - f x' + Φ (u - x')) / (u - x') =
          -((-f u - -f x' - Φ (u - x')) / (u - x')) := by ring
      linarith
  have hup_right : ∀ y' ∈ I, u < y' →
      (∀ z ∈ S₁ u, z ≤ (f y' - f u + Φ (y' - u)) / (y' - u)) ∧
      (∀ z ∈ S₂ u, z ≤ (f y' - f u + Φ (y' - u)) / (y' - u)) := by
    intro y' hy' huy'
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, hau, rfl⟩
      exact ((abs_secant_sub_iff_and_neg Φ f a u y').mp (hsec a ha u hu y' hy' hau huy')).1
    · rintro _ ⟨b, hb, hub, rfl⟩
      rcases lt_trichotomy b y' with hby' | rfl | hy'b
      · exact secant_left_le_right_of_abs
          (abs_secant_sub_right_le hI_open hΦ hΦ_mono hsec hu hb hy' hub hby')
      · have hΦ_nn : 0 ≤ Φ (b - u) :=
          isErrorFun_iff.mp hΦ _ (sub_mem_errorDom_of_mem hI_open hu hb hub.le)
        exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hub).le
      · refine secant_left_le_right_of_abs ?_
        rw [abs_sub_comm, add_comm (Φ (b - u) / (b - u))]
        exact abs_secant_sub_right_le hI_open hΦ hΦ_mono hsec hu hy' hb huy' hy'b
  have hS₁_bdd : BddAbove (S₁ u) := ⟨_, (hup_left x₀ hx₀ hx₀u).1⟩
  have hS₂_bdd : BddAbove (S₂ u) := ⟨_, (hup_left x₀ hx₀ hx₀u).2⟩
  rcases lt_trichotomy x u with hxu | rfl | hux
  · have hux_pos : 0 < u - x := sub_pos.mpr hxu
    have hlow : (f u - f x - Φ (u - x)) / (u - x) ≤ φ u :=
      (le_csSup hS₁_bdd ⟨x, hx, hxu, rfl⟩).trans (le_max_left _ _)
    have hhigh : φ u ≤ (f u - f x + Φ (u - x)) / (u - x) :=
      max_le (csSup_le hS₁_ne (hup_left x hx hxu).1) (csSup_le hS₂_ne (hup_left x hx hxu).2)
    rw [div_le_iff₀ hux_pos] at hlow
    rw [le_div_iff₀ hux_pos] at hhigh
    rw [abs_of_pos hux_pos, abs_le]
    constructor <;> linarith
  · have h0 : 0 ≤ Φ 0 := isErrorFun_iff.mp hΦ 0 (zero_mem_errorDom ⟨x, hx⟩ hI_open)
    simpa using h0
  · have hxu_pos : 0 < x - u := sub_pos.mpr hux
    have hlow : (f x - f u - Φ (x - u)) / (x - u) ≤ φ u :=
      (le_csSup hS₂_bdd ⟨x, hx, hux, rfl⟩).trans (le_max_right _ _)
    have hhigh : φ u ≤ (f x - f u + Φ (x - u)) / (x - u) :=
      max_le (csSup_le hS₁_ne (hup_right x hx hux).1) (csSup_le hS₂_ne (hup_right x hx hux).2)
    rw [div_le_iff₀ hxu_pos] at hlow
    rw [le_div_iff₀ hxu_pos] at hhigh
    rw [abs_sub_comm u x, abs_of_pos hxu_pos, abs_le]
    constructor <;> linarith

/-- Four-way characterization of $\Phi$-affine functions on an open convex set $I \subseteq
\mathbb{R}$ when $\Phi$ is an error function monotone increasing on `errorDom I`: $\Phi$-affinity,
the absolute secant-slope bound, existence of an absolute $\Phi$-slope function, and Jensen's
finite convex-combination absolute-error inequality. -/
theorem isPhiAffineOn_tfae {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {Φ : ℝ → ℝ} (hΦ : IsErrorFun I Φ) (hΦ_mono : MonotoneOn Φ (errorDom I)) {f : ℝ → ℝ} :
    List.TFAE [
      IsPhiAffineOn Φ I f,
      ∀ x ∈ I, ∀ u ∈ I, ∀ y ∈ I, x < u → u < y →
        |(f u - f x) / (u - x) - (f y - f u) / (y - u)| ≤
          Φ (u - x) / (u - x) + Φ (y - u) / (y - u),
      ∃ φ : ℝ → ℝ, IsAbsPhiSlopeOn Φ I f φ,
      ∀ (n : ℕ) (x t : Fin n → ℝ), (∀ i, x i ∈ I) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
        |f (∑ i, t i * x i) - ∑ i, t i * f (x i)| ≤ ∑ i, t i * Φ |(∑ j, t j * x j) - x i|
    ] := by
  have hgen := isPhiAffineOn_tfae_general hI_open hI_conv hΦ (f := f)
  tfae_have 1 → 2 := (hgen.out 1 2).mp
  tfae_have 2 → 3 := isPhiAffineOn_exists_isAbsPhiSlopeOn_of_monotoneOn hI_open hΦ hΦ_mono
  tfae_have 3 → 1 := fun ⟨_, hφ⟩ ↦ hφ.isPhiAffineOn hI_conv
  tfae_have 1 ↔ 4 := hgen.out 1 3
  tfae_finish

/-! ### Approximate monotonicity and Hölder regularity of slope functions -/

/-- On an open set $I \subseteq \mathbb{R}$, every $\Phi$-slope function for $f$ on $I$ is
$\Phi^*$-monotone on $I$. -/
theorem IsPhiSlopeOn.isPhiMonotoneOn_phiStar {I : Set ℝ} (hI_open : IsOpen I)
    {Φ f φ : ℝ → ℝ} (hφ : IsPhiSlopeOn Φ I f φ) :
    IsPhiMonotoneOn (phiStar Φ I) I φ := by
  rw [isPhiMonotoneOn_iff]
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp [phiStar_zero]
  · have hyx_pos : 0 < y - x := sub_pos.mpr hlt
    have hyx_int : y - x ∈ interiorErrorDom I := sub_mem_interiorErrorDom_of_lt hI_open hx hy hlt
    have h1 := isPhiSlopeOn_iff.mp hφ y hy x hx
    have h2 := isPhiSlopeOn_iff.mp hφ x hx y hy
    rw [abs_sub_comm x y, abs_of_pos hyx_pos] at h1
    rw [abs_of_pos hyx_pos] at h2
    have hmul : (y - x) * (φ x - φ y) ≤ 2 * Φ (y - x) := by linarith
    have hdiv : φ x - φ y ≤ 2 * Φ (y - x) / (y - x) := (le_div_iff₀' hyx_pos).mpr hmul
    rw [← phiStar_of_mem_interiorErrorDom hyx_int] at hdiv
    linarith

/-- On an open set $I \subseteq \mathbb{R}$, every absolute $\Phi$-slope function for $f$ on $I$
is $\Phi^*$-Hölder on $I$. -/
theorem IsAbsPhiSlopeOn.isPhiHolderOn_phiStar {I : Set ℝ} (hI_open : IsOpen I)
    {Φ f φ : ℝ → ℝ} (hφ : IsAbsPhiSlopeOn Φ I f φ) :
    IsPhiHolderOn (phiStar Φ I) I φ := by
  rw [isPhiHolderOn_iff]
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp [phiStar_zero]
  · have hxy_int : |x - y| ∈ interiorErrorDom I :=
      abs_sub_mem_interiorErrorDom_of_ne hI_open hx hy hxy
    have hxy_pos : 0 < |x - y| := hxy_int.1
    have h1 := isAbsPhiSlopeOn_iff.mp hφ y hy x hx
    have h2 := isAbsPhiSlopeOn_iff.mp hφ x hx y hy
    rw [abs_sub_comm y x] at h2
    have hid : (y - x) * (φ x - φ y) =
        (f x - f y - (x - y) * φ x) + (f y - f x - (y - x) * φ y) := by ring
    have hmul : |x - y| * |φ x - φ y| ≤ 2 * Φ |x - y| := by
      calc
        |x - y| * |φ x - φ y| = |y - x| * |φ x - φ y| := by rw [abs_sub_comm]
        _ = |(y - x) * (φ x - φ y)| := (abs_mul _ _).symm
        _ = |(f x - f y - (x - y) * φ x) + (f y - f x - (y - x) * φ y)| := by rw [hid]
        _ ≤ |f x - f y - (x - y) * φ x| + |f y - f x - (y - x) * φ y| := abs_add_le _ _
        _ ≤ Φ |x - y| + Φ |x - y| := add_le_add h1 h2
        _ = 2 * Φ |x - y| := (two_mul _).symm
    have hdiv : |φ x - φ y| ≤ 2 * Φ |x - y| / |x - y| := by
      rw [le_div_iff₀' hxy_pos]
      exact hmul
    rwa [← phiStar_of_mem_interiorErrorDom hxy_int] at hdiv

/-- On an open convex set $I \subseteq \mathbb{R}$, every $\Phi$-affine function for a monotone
error function $\Phi$ on `errorDom I` admits an absolute $\Phi$-slope function that is both
$\Phi^*$-Hölder and $\Phi^*$-monotone on $I$. -/
theorem IsPhiAffineOn.exists_isAbsPhiSlopeOn_and_isPhiHolderOn_phiStar {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {Φ f : ℝ → ℝ} (hΦ : IsErrorFun I Φ)
    (hΦ_mono : MonotoneOn Φ (errorDom I)) (hf : IsPhiAffineOn Φ I f) :
    ∃ φ : ℝ → ℝ, IsAbsPhiSlopeOn Φ I f φ ∧ IsPhiHolderOn (phiStar Φ I) I φ ∧
      IsPhiMonotoneOn (phiStar Φ I) I φ := by
  obtain ⟨φ, hφ⟩ := ((isPhiAffineOn_tfae hI_open hI_conv hΦ hΦ_mono).out 1 3).mp hf
  exact ⟨φ, hφ, hφ.isPhiHolderOn_phiStar hI_open,
    hφ.isPhiSlopeOn.isPhiMonotoneOn_phiStar hI_open⟩

/-! ### Concrete non-degenerate witnesses -/

/-- The error function $t \mapsto t^2$ belongs to `IsErrorFun` on $(-1, 2)$. -/
theorem isErrorFun_sq_Ioo : IsErrorFun (Set.Ioo (-1 : ℝ) 2) (fun t ↦ t ^ 2) := by
  rw [isErrorFun_iff]
  intro t _
  exact sq_nonneg t

/-- The error function $t \mapsto t^2$ is monotone increasing on `errorDom (Set.Ioo (-1) 2)`. -/
theorem monotoneOn_sq_errorDom_Ioo :
    MonotoneOn (fun t : ℝ ↦ t ^ 2) (errorDom (Set.Ioo (-1 : ℝ) 2)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := (mem_errorDom_iff.mp hx).1
  have hy0 : 0 ≤ y := (mem_errorDom_iff.mp hy).1
  nlinarith

/-- On $(-1, 2)$, $u \mapsto 2u$ is an absolute $(t \mapsto t^2)$-slope function for
$x \mapsto x^2$. -/
theorem isAbsPhiSlopeOn_sq_Ioo :
    IsAbsPhiSlopeOn (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2) (fun x ↦ x ^ 2) (fun u ↦ 2 * u) := by
  rw [isAbsPhiSlopeOn_iff]
  intro x _ u _
  rw [show u ^ 2 - x ^ 2 - (u - x) * (2 * u) = -((u - x) ^ 2) by ring, abs_neg,
    abs_of_nonneg (sq_nonneg _), sq_abs]

/-- On $(-1, 2)$, the absolute $(t \mapsto t^2)$-slope function $u \mapsto 2u$ is
$(t \mapsto t^2)^*$-Hölder. -/
theorem isPhiHolderOn_phiStar_sq_Ioo :
    IsPhiHolderOn (phiStar (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2))
      (Set.Ioo (-1 : ℝ) 2) (fun u ↦ 2 * u) :=
  isAbsPhiSlopeOn_sq_Ioo.isPhiHolderOn_phiStar isOpen_Ioo

/-- On $(-1, 2)$, the $(t \mapsto t^2)$-slope function $u \mapsto 2u$ is
$(t \mapsto t^2)^*$-monotone. -/
theorem isPhiMonotoneOn_phiStar_sq_Ioo :
    IsPhiMonotoneOn (phiStar (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2))
      (Set.Ioo (-1 : ℝ) 2) (fun u ↦ 2 * u) :=
  isAbsPhiSlopeOn_sq_Ioo.isPhiSlopeOn.isPhiMonotoneOn_phiStar isOpen_Ioo

/-- On $(-1, 2)$, $u \mapsto -2u$ is an absolute $(t \mapsto t^2)$-slope function for
$x \mapsto -x^2$. -/
theorem isAbsPhiSlopeOn_neg_sq_Ioo :
    IsAbsPhiSlopeOn (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2) (fun x ↦ -(x ^ 2))
      (fun u ↦ -(2 * u)) :=
  isAbsPhiSlopeOn_sq_Ioo.neg

/-- On $(-1, 2)$, the slope function $u \mapsto -2u$ of $x \mapsto -x^2$ is
$(t \mapsto t^2)^*$-monotone. -/
theorem isPhiMonotoneOn_phiStar_neg_sq_Ioo :
    IsPhiMonotoneOn (phiStar (fun t ↦ t ^ 2) (Set.Ioo (-1 : ℝ) 2))
      (Set.Ioo (-1 : ℝ) 2) (fun u ↦ -(2 * u)) :=
  isAbsPhiSlopeOn_neg_sq_Ioo.isPhiSlopeOn.isPhiMonotoneOn_phiStar isOpen_Ioo

/-- The function $u \mapsto -2u$ is not classically monotone on $(-1, 2)$, witnessing that
$\Phi^*$-monotonicity does not force classical monotonicity. -/
theorem not_monotoneOn_neg_two_mul_Ioo :
    ¬ MonotoneOn (fun u : ℝ ↦ -(2 * u)) (Set.Ioo (-1 : ℝ) 2) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 2 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1) 2 := by norm_num
  have hle := h h0 h1 zero_le_one
  norm_num at hle

/-- Joint benchmark check applying the $\Phi$-affine characterization to $x \mapsto x^2$ on
$(-1, 2)$, which is $(t \mapsto t^2)$-affine but not concave (`not_concaveOn_sq_Ioo`). -/
theorem convexComb_abs_sq_Ioo :
    ∀ (n : ℕ) (x t : Fin n → ℝ), (∀ i, x i ∈ Set.Ioo (-1 : ℝ) 2) → (∀ i, 0 ≤ t i) →
      (∑ i, t i = 1) →
      |(∑ i, t i * x i) ^ 2 - ∑ i, t i * (x i) ^ 2| ≤
        ∑ i, t i * |(∑ j, t j * x j) - x i| ^ 2 :=
  ((isPhiAffineOn_tfae isOpen_Ioo (convex_Ioo (-1) 2) isErrorFun_sq_Ioo
    monotoneOn_sq_errorDom_Ioo).out 1 4).mp isPhiAffineOn_sq_Ioo

end Papers.arxiv_2012_12066

end
