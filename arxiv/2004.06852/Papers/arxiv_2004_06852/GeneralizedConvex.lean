module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaroni Robles, José Sanabria, Rainier
   Sánchez, "On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets",
   arXiv:2004.06852v1, https://arxiv.org/abs/2004.06852, DOI:
   https://doi.org/10.1142/S0218348X21502030. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06852.IntegralProperties

import Mathlib.Analysis.Convex.Deriv

/-!
# Generalized Strongly $\eta$-Convex Functions and Optimality

Formalization of generalized convexity classes, Remark 2.2, Example 2.3, boundedness/continuity/
integrability regularity on $[a, b]$, and the optimality theorem from Sections 1–2 of
Zaroni Robles, José E. Sanabria, and Rainier V. Sánchez C., *On a Generalization of Strongly
$\eta$-Convex Functions via Fractal Sets* (`arXiv:2004.06852v1`).

## Main declarations

- `Papers.arxiv_2004_06852.IsStronglyEtaConvex`: classical strongly $\eta$-convex functions.
- `Papers.arxiv_2004_06852.IsGenEtaConvex`: generalized $\eta$-convex functions
  $\eta$-$GC_\alpha(I)$.
- `Papers.arxiv_2004_06852.IsGenStronglyConvex`: generalized strongly convex functions
  $GSC_\alpha^c(I)$.
- `Papers.arxiv_2004_06852.IsGenStronglyEtaConvex`: generalized strongly $\eta$-convex
  functions $\eta$-$GSC_\alpha^c(I)$, with specializations, diagonal/difference bounds, and
  transfer from $GSC_\alpha^c(I)$.
- `Papers.arxiv_2004_06852.example_sq_isGenStronglyEtaConvex`: verification that
  $f(x) = (1 + c^\alpha) x^{2\alpha}$ belongs to $\eta$-$GSC_\alpha^c(I)$ for
  $\eta(u, v) = a^\alpha u + b^\alpha v$ with $a \ge 1$, $b \ge -1$.
- `Papers.arxiv_2004_06852.IsGenStronglyEtaConvex.bddOn_Icc`,
  `Papers.arxiv_2004_06852.IsGenStronglyEtaConvex.continuousOn_Ioo`,
  `Papers.arxiv_2004_06852.IsGenStronglyEtaConvex.isLocalFracIntegrableOn`: boundedness,
  interior continuity, and automatic local fractional integrability of $\eta$-$GSC_\alpha^c([a, b])$
  functions when $\eta$ is bounded above on $f([a, b]) \times f([a, b])$.
- `Papers.arxiv_2004_06852.IsGenStronglyEtaConvex.eta_ge_modulus_of_isMinOn`: optimality
  condition at a minimum of a locally fractionally differentiable $\eta$-$GSC_\alpha^c(I)$
  function on a convex subset $I \subseteq \mathbb{R}$.

## Source correspondence

- `main.tex` (`arXiv:2004.06852v1`):
  - Section 1, Definition 1.1 (lines 99–103): `IsStronglyEtaConvex`
  - Section 1, Definition 1.5 (lines 163–169): `IsGenEtaConvex`
  - Section 1, Definition 1.6 (lines 176–183): `IsGenStronglyConvex`
  - Section 2, Definition 2.1 (lines 191–197): `IsGenStronglyEtaConvex`
  - Section 2, Remark 2.2 (lines 201–218): `isGenStronglyEtaConvex_one_iff_isStronglyEtaConvex`,
    `isGenStronglyEtaConvex_zero_iff_isGenEtaConvex`,
    `isGenStronglyEtaConvex_one_zero_iff_isEtaConvex`,
    `isGenStronglyEtaConvex_sub_iff_isGenStronglyConvex`, `IsGenStronglyEtaConvex.eta_self_nonneg`,
    `IsGenStronglyEtaConvex.sub_le_eta`, `IsGenStronglyConvex.isGenStronglyEtaConvex`
  - Section 2, Example 2.3 (lines 222–241): `example_sq_isGenStronglyEtaConvex`
  - Section 2, Theorem 2.4 (lines 244–274): `IsGenStronglyEtaConvex.eta_ge_modulus_of_isMinOn`
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2004_06852

/-! ### Classical and generalized $\eta$-convexity definitions -/

/-- A function $f : I \to \mathbb{R}$ is strongly $\eta$-convex on $I$ with respect to
$\eta : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and modulus $c \ge 0$ if
$f(t x + (1 - t) y) \le f(y) + t \eta(f(x), f(y)) - c t (1 - t)(x - y)^2$
for all $x, y \in I$ and $t \in [0, 1]$. -/
def IsStronglyEtaConvex (f : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (c : ℝ) (I : Set ℝ) : Prop :=
  0 ≤ c ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
    f (t * x + (1 - t) * y) ≤ f y + t * η (f x) (f y) - c * t * (1 - t) * (x - y) ^ 2

theorem isStronglyEtaConvex_def (f : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (c : ℝ) (I : Set ℝ) :
    IsStronglyEtaConvex f η c I ↔
      0 ≤ c ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤ f y + t * η (f x) (f y) - c * t * (1 - t) * (x - y) ^ 2 :=
  Iff.rfl

/-- A function $f : I \to \mathbb{R}^\alpha$ is generalized $\eta$-convex ($\eta$-$GC_\alpha(I)$)
with respect to $\eta : \mathbb{R}^\alpha \times \mathbb{R}^\alpha \to \mathbb{R}^\alpha$ if
$f(t x + (1 - t) y) \le f(y) + t^\alpha \eta(f(x), f(y))$
for all $x, y \in I$ and $t \in [0, 1]$. -/
def IsGenEtaConvex {α : ℝ} (f : ℝ → FractalReal α)
    (η : FractalReal α → FractalReal α → FractalReal α) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
    f (t * x + (1 - t) * y) ≤ f y + FractalReal.ofReal α t * η (f x) (f y)

theorem isGenEtaConvex_def {α : ℝ} (f : ℝ → FractalReal α)
    (η : FractalReal α → FractalReal α → FractalReal α) (I : Set ℝ) :
    IsGenEtaConvex f η I ↔
      ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤ f y + FractalReal.ofReal α t * η (f x) (f y) :=
  Iff.rfl

/-- A function $f : I \to \mathbb{R}^\alpha$ is generalized strongly convex ($GSC_\alpha^c(I)$) with
modulus $c \ge 0$ if
$f(t x + (1 - t) y) \le t^\alpha f(x) + (1 - t)^\alpha f(y) -
c^\alpha t^\alpha (1 - t)^\alpha (x - y)^{2\alpha}$
for all $x, y \in I$ and $t \in [0, 1]$. -/
def IsGenStronglyConvex {α : ℝ} (f : ℝ → FractalReal α) (c : ℝ) (I : Set ℝ) : Prop :=
  0 ≤ c ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
    f (t * x + (1 - t) * y) ≤
      FractalReal.ofReal α t * f x + FractalReal.ofReal α (1 - t) * f y -
        FractalReal.ofReal α c * FractalReal.ofReal α t * FractalReal.ofReal α (1 - t) *
          FractalReal.ofReal α ((x - y) ^ 2)

theorem isGenStronglyConvex_def {α : ℝ} (f : ℝ → FractalReal α) (c : ℝ) (I : Set ℝ) :
    IsGenStronglyConvex f c I ↔
      0 ≤ c ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤
          FractalReal.ofReal α t * f x + FractalReal.ofReal α (1 - t) * f y -
            FractalReal.ofReal α c * FractalReal.ofReal α t * FractalReal.ofReal α (1 - t) *
              FractalReal.ofReal α ((x - y) ^ 2) :=
  Iff.rfl

/-- A function $f : I \to \mathbb{R}^\alpha$ is generalized strongly $\eta$-convex
($\eta$-$GSC_\alpha^c(I)$) with respect to $\eta$ and modulus $c \ge 0$ if
$f(t x + (1 - t) y) \le f(y) + t^\alpha \eta(f(x), f(y)) -
c^\alpha t^\alpha (1 - t)^\alpha (x - y)^{2\alpha}$
for all $x, y \in I$ and $t \in [0, 1]$. -/
def IsGenStronglyEtaConvex {α : ℝ} (f : ℝ → FractalReal α)
    (η : FractalReal α → FractalReal α → FractalReal α) (c : ℝ) (I : Set ℝ) : Prop :=
  0 ≤ c ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
    f (t * x + (1 - t) * y) ≤
      f y + FractalReal.ofReal α t * η (f x) (f y) -
        FractalReal.ofReal α c * FractalReal.ofReal α t * FractalReal.ofReal α (1 - t) *
          FractalReal.ofReal α ((x - y) ^ 2)

theorem isGenStronglyEtaConvex_def {α : ℝ} (f : ℝ → FractalReal α)
    (η : FractalReal α → FractalReal α → FractalReal α) (c : ℝ) (I : Set ℝ) :
    IsGenStronglyEtaConvex f η c I ↔
      0 ≤ c ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
        f (t * x + (1 - t) * y) ≤
          f y + FractalReal.ofReal α t * η (f x) (f y) -
            FractalReal.ofReal α c * FractalReal.ofReal α t * FractalReal.ofReal α (1 - t) *
              FractalReal.ofReal α ((x - y) ^ 2) :=
  Iff.rfl

/-! ### Remark 2.2: Specializations and basic structural properties -/

/-- Specialization to $\alpha = 1$: via the coordinate isomorphism `FractalReal.val`,
$\eta$-$GSC_1^c(I)$ coincides with classical strong $\eta$-convexity. -/
theorem isGenStronglyEtaConvex_one_iff_isStronglyEtaConvex
    (f : ℝ → FractalReal 1) (η : FractalReal 1 → FractalReal 1 → FractalReal 1)
    (c : ℝ) (I : Set ℝ) :
    IsGenStronglyEtaConvex f η c I ↔
      IsStronglyEtaConvex (fun x ↦ (f x).val)
        (fun u v ↦ (η (FractalReal.ofReal 1 u) (FractalReal.ofReal 1 v)).val) c I := by
  simp only [isGenStronglyEtaConvex_def, isStronglyEtaConvex_def, FractalReal.le_iff_val_le,
    FractalReal.val_sub, FractalReal.val_add, FractalReal.val_mul, FractalReal.val_ofReal,
    FractalReal.ofReal_val]

/-- Specialization to $c = 0$: $\eta$-$GSC_\alpha^0(I)$ coincides with generalized
$\eta$-convexity $\eta$-$GC_\alpha(I)$. -/
theorem isGenStronglyEtaConvex_zero_iff_isGenEtaConvex {α : ℝ} (f : ℝ → FractalReal α)
    (η : FractalReal α → FractalReal α → FractalReal α) (I : Set ℝ) :
    IsGenStronglyEtaConvex f η 0 I ↔ IsGenEtaConvex f η I := by
  simp [isGenStronglyEtaConvex_def, isGenEtaConvex_def]

/-- Specialization to $\alpha = 1$ and $c = 0$: $\eta$-$GSC_1^0(I)$ coincides with classical
$\eta$-convexity (`IsGenEtaConvex` / `IsStronglyEtaConvex` with `α = 1`, `c = 0`). -/
theorem isGenStronglyEtaConvex_one_zero_iff_isEtaConvex
    (f : ℝ → FractalReal 1) (η : FractalReal 1 → FractalReal 1 → FractalReal 1) (I : Set ℝ) :
    IsGenStronglyEtaConvex f η 0 I ↔
      ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1,
        (f (t * x + (1 - t) * y)).val ≤
          (f y).val +
            t * (η (FractalReal.ofReal 1 (f x).val) (FractalReal.ofReal 1 (f y).val)).val := by
  rw [isGenStronglyEtaConvex_one_iff_isStronglyEtaConvex, isStronglyEtaConvex_def]
  simp

/-- Specialization to $\eta(u, v) = u - v$: generalized strongly
$\eta$-convexity coincides with generalized strong convexity $GSC_\alpha^c(I)$. -/
theorem isGenStronglyEtaConvex_sub_iff_isGenStronglyConvex {α : ℝ} (f : ℝ → FractalReal α)
    (c : ℝ) (I : Set ℝ) :
    IsGenStronglyEtaConvex f (fun u v ↦ u - v) c I ↔ IsGenStronglyConvex f c I := by
  simp only [isGenStronglyEtaConvex_def, isGenStronglyConvex_def]
  refine and_congr_right fun _ ↦ ?_
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦
    forall_congr' fun y ↦ forall_congr' fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_mul, FractalReal.val_ofReal]
  constructor <;> intro h <;> linarith

/-- Any $f \in \eta$-$GSC_\alpha^c(I)$ satisfies $0^\alpha \le \eta(f(x), f(x))$ for all
$x \in I$. -/
theorem IsGenStronglyEtaConvex.eta_self_nonneg {α : ℝ} {f : ℝ → FractalReal α}
    {η : FractalReal α → FractalReal α → FractalReal α} {c : ℝ} {I : Set ℝ}
    (hf : IsGenStronglyEtaConvex f η c I) {x : ℝ} (hx : x ∈ I) :
    0 ≤ η (f x) (f x) := by
  have h := hf.2 x hx x hx 1 ⟨zero_le_one, le_rfl⟩
  simp only [FractalReal.le_iff_val_le, one_mul, sub_self, zero_mul, add_zero,
    FractalReal.val_sub, FractalReal.val_add, FractalReal.val_mul, FractalReal.val_ofReal,
    mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  change (0 : ℝ) ≤ (η (f x) (f x)).val
  linarith

/-- Any $f \in \eta$-$GSC_\alpha^c(I)$ satisfies $f(x) - f(y) \le \eta(f(x), f(y))$ for all
$x, y \in I$. -/
theorem IsGenStronglyEtaConvex.sub_le_eta {α : ℝ} {f : ℝ → FractalReal α}
    {η : FractalReal α → FractalReal α → FractalReal α} {c : ℝ} {I : Set ℝ}
    (hf : IsGenStronglyEtaConvex f η c I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x - f y ≤ η (f x) (f y) := by
  have h := hf.2 x hx y hy 1 ⟨zero_le_one, le_rfl⟩
  simp only [FractalReal.le_iff_val_le, one_mul, sub_self, zero_mul, add_zero,
    FractalReal.val_sub, FractalReal.val_add, FractalReal.val_mul, FractalReal.val_ofReal,
    mul_zero, sub_zero] at h
  change (f x).val - (f y).val ≤ (η (f x) (f y)).val
  linarith

/-- If $f \in GSC_\alpha^c(I)$ and $\eta(u, v) \ge u - v$ for all $u, v \in \mathbb{R}^\alpha$,
then $f \in \eta$-$GSC_\alpha^c(I)$. -/
theorem IsGenStronglyConvex.isGenStronglyEtaConvex {α : ℝ} {f : ℝ → FractalReal α} {c : ℝ}
    {I : Set ℝ} (hf : IsGenStronglyConvex f c I)
    (η : FractalReal α → FractalReal α → FractalReal α)
    (hη : ∀ u v : FractalReal α, u - v ≤ η u v) :
    IsGenStronglyEtaConvex f η c I := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩
  have h0 := hf.2 x hx y hy t ht
  have hη_xy : (f x).val - (f y).val ≤ (η (f x) (f y)).val := hη (f x) (f y)
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_mul, FractalReal.val_ofReal] at h0 ⊢
  have hmul : t * ((f x).val - (f y).val) ≤ t * (η (f x) (f y)).val :=
    mul_le_mul_of_nonneg_left hη_xy ht.1
  linarith

/-! ### Example 2.3 -/

/-- For $g(x) = x^{2\alpha}$ and $c \ge 0$, the function
$f(x) = g(x) + c^\alpha x^{2\alpha}$ is generalized strongly $\eta$-convex on any subset
$I \subseteq \mathbb{R}$ with respect to $\eta(u, v) = a^\alpha u + b^\alpha v$ whenever
$a \ge 1$ and $b \ge -1$ (specializing to $GSC_\alpha^c(I)$ at $a = 1, b = -1$ and to
$\eta(u, v) = 2^\alpha u + v$ at $a = 2, b = 1$). -/
theorem example_sq_isGenStronglyEtaConvex {α c a b : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ a) (hb : -1 ≤ b)
    (I : Set ℝ) :
    IsGenStronglyEtaConvex
      (fun x ↦ FractalReal.ofReal α (x ^ 2) + FractalReal.ofReal α c * FractalReal.ofReal α (x ^ 2))
      (fun u v ↦ FractalReal.ofReal α a * u + FractalReal.ofReal α b * v) c I := by
  refine ⟨hc, fun x _ y _ t ht ↦ ?_⟩
  simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
    FractalReal.val_mul, FractalReal.val_ofReal]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hmain : (t * x + (1 - t) * y) ^ 2 ≤ y ^ 2 + t * (a * x ^ 2 + b * y ^ 2) -
      t * (1 - t) * (x - y) ^ 2 := by
    have hquad : (t * x + (1 - t) * y) ^ 2 - (y ^ 2 + t * (x ^ 2 - y ^ 2) -
        t * (1 - t) * (x - y) ^ 2) = 0 := by ring
    have hη_ge : x ^ 2 - y ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have h1 : x ^ 2 ≤ a * x ^ 2 := le_mul_of_one_le_left hx2 ha
      have h2 : -y ^ 2 ≤ b * y ^ 2 := by nlinarith
      linarith
    have hmul : t * (x ^ 2 - y ^ 2) ≤ t * (a * x ^ 2 + b * y ^ 2) :=
      mul_le_mul_of_nonneg_left hη_ge ht0
    linarith
  have hc_mul : c * (t * x + (1 - t) * y) ^ 2 ≤ c * (y ^ 2 + t * (a * x ^ 2 + b * y ^ 2) -
      t * (1 - t) * (x - y) ^ 2) := mul_le_mul_of_nonneg_left hmain hc
  linarith [show c * (y ^ 2 + t * (a * x ^ 2 + b * y ^ 2) - t * (1 - t) * (x - y) ^ 2) =
      c * y ^ 2 + t * (a * (c * x ^ 2) + b * (c * y ^ 2)) - c * t * (1 - t) * (x - y) ^ 2 by ring,
    show y ^ 2 + c * y ^ 2 + t * (a * (x ^ 2 + c * x ^ 2) + b * (y ^ 2 + c * y ^ 2)) -
        c * t * (1 - t) * (x - y) ^ 2 =
      (y ^ 2 + t * (a * x ^ 2 + b * y ^ 2)) +
        (c * y ^ 2 + t * (a * (c * x ^ 2) + b * (c * y ^ 2)) - c * t * (1 - t) * (x - y) ^ 2) by
      ring,
    show 0 ≤ t * (1 - t) * (x - y) ^ 2 from
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)]

/-! ### Boundedness, interior continuity, and integrability of $\eta$-$GSC_\alpha^c([a, b])$ -/

/-- Any $f \in \eta$-$GSC_\alpha^c([a, b])$ with $\eta$ bounded above on
$f([a, b]) \times f([a, b])$ is bounded on $[a, b]$. -/
theorem IsGenStronglyEtaConvex.bddOn_Icc {α : ℝ} {f : ℝ → FractalReal α}
    {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ} (hab : a ≤ b)
    (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) :
    ∃ M : ℝ, ∀ x ∈ Icc a b, |(f x).val| ≤ M := by
  let m : ℝ := (a + b) / 2
  have hm_mem : m ∈ Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hMη_nonneg : 0 ≤ Mη.val :=
    le_trans (hf.eta_self_nonneg hm_mem) (hMη m hm_mem m hm_mem)
  have hupper : ∀ x ∈ Icc a b, (f x).val ≤ max (f a).val (f b).val + Mη.val := by
    intro x hx
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hxa : x = a := le_antisymm hx.2 hx.1
      rw [hxa]
      linarith [le_max_left (f a).val (f a).val]
    · let t : ℝ := (x - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
        (div_le_one hba).mpr (by linarith [hx.2])⟩
      have hconv_pt : t * b + (1 - t) * a = x := by
        dsimp only [t]; field_simp; ring
      have hconv := hf.2 b ⟨hab, le_rfl⟩ a ⟨le_rfl, hab⟩ t ht_mem
      rw [hconv_pt] at hconv
      simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
        FractalReal.val_mul, FractalReal.val_ofReal] at hconv
      have hη_ab : (η (f b) (f a)).val ≤ Mη.val := hMη b ⟨hab, le_rfl⟩ a ⟨le_rfl, hab⟩
      have hterm_nonneg : 0 ≤ c * t * (1 - t) * (b - a) ^ 2 := by
        refine mul_nonneg (mul_nonneg (mul_nonneg hf.1 ht_mem.1) (sub_nonneg.mpr ht_mem.2))
          (sq_nonneg _)
      have htη : t * (η (f b) (f a)).val ≤ Mη.val :=
        (mul_le_mul_of_nonneg_left hη_ab ht_mem.1).trans
          (mul_le_of_le_one_left hMη_nonneg ht_mem.2)
      have hfa_max : (f a).val ≤ max (f a).val (f b).val := le_max_left _ _
      linarith
  have hlower : ∀ x ∈ Icc a b, (f m).val - Mη.val / 2 ≤ (f x).val := by
    intro x hx
    have hrefl_mem : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hm_mid : (1 / 2 : ℝ) * (a + b - x) + (1 - 1 / 2) * x = m := by
      dsimp only [m]; ring
    have hconv := hf.2 (a + b - x) hrefl_mem x hx (1 / 2) (by norm_num)
    rw [hm_mid] at hconv
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal] at hconv
    have hη_bd : (η (f (a + b - x)) (f x)).val ≤ Mη.val := hMη _ hrefl_mem _ hx
    have hterm_nonneg : 0 ≤ c * (1 / 2) * (1 - 1 / 2) * ((a + b - x) - x) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hf.1 (by norm_num)) (by norm_num)) (sq_nonneg _)
    linarith
  let U : ℝ := max (f a).val (f b).val + Mη.val
  let L : ℝ := (f m).val - Mη.val / 2
  refine ⟨max |U| |L|, fun x hx ↦ ?_⟩
  have hux : (f x).val ≤ U := hupper x hx
  have hlx : L ≤ (f x).val := hlower x hx
  rw [abs_le]
  constructor
  · have := neg_abs_le L
    have := le_max_right |U| |L|
    linarith
  · have := le_abs_self U
    have := le_max_left |U| |L|
    linarith

/-- Any $f \in \eta$-$GSC_\alpha^c([a, b])$ with $\eta$ bounded above on
$f([a, b]) \times f([a, b])$ is continuous on $(a, b)$. -/
theorem IsGenStronglyEtaConvex.continuousOn_Ioo {α : ℝ} {f : ℝ → FractalReal α}
    {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ} (hab : a ≤ b)
    (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) :
    ContinuousOn f (Ioo a b) := by
  have hf_val_cont : ContinuousOn (fun x ↦ (f x).val) (Ioo a b) → ContinuousOn f (Ioo a b) := by
    intro h
    have hcomp : ContinuousOn (fun x ↦ FractalReal.ofReal α (f x).val) (Ioo a b) :=
      (FractalReal.continuous_ofReal α).comp_continuousOn h
    simpa only [FractalReal.ofReal_val] using hcomp
  refine hf_val_cont ?_
  obtain ⟨M, hM⟩ := hf.bddOn_Icc hab hMη
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨le_rfl, hab⟩)
  have hMη_nonneg : 0 ≤ Mη.val :=
    le_trans (hf.eta_self_nonneg ⟨le_rfl, hab⟩) (hMη a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  let d₀ : ℝ := min (x₀ - a) (b - x₀)
  have hd₀_pos : 0 < d₀ := lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)
  let K : ℝ := Mη.val + c * (b - a) ^ 2 + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ c * (b - a) ^ 2 := mul_nonneg hf.1 (sq_nonneg _)
    linarith
  let δ : ℝ := min (d₀ / 2) ((d₀ / 2) * (ε / K))
  have hδ_pos : 0 < δ := lt_min (half_pos hd₀_pos) (mul_pos (half_pos hd₀_pos) (div_pos hε hK_pos))
  have hdiff_upper : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b →
      |u - x₀| < d₀ / 2 → |v - u| < d₀ / 2 → (f v).val - (f u).val ≤ K * |v - u| / (d₀ / 2) := by
    intro u v hu hv hu_near huv_lt
    let z : ℝ := if u ≤ v then b else a
    have hz_mem : z ∈ Icc a b := by
      dsimp only [z]; split_ifs
      · exact ⟨hab, le_rfl⟩
      · exact ⟨le_rfl, hab⟩
    have hz_dist : d₀ / 2 < |z - u| := by
      have hu_a : d₀ / 2 < u - a := by
        have h1 : d₀ ≤ x₀ - a := min_le_left _ _
        have h2 : -(d₀ / 2) < u - x₀ := (abs_lt.mp hu_near).1
        linarith
      have hb_u : d₀ / 2 < b - u := by
        have h1 : d₀ ≤ b - x₀ := min_le_right _ _
        have h2 : u - x₀ < d₀ / 2 := (abs_lt.mp hu_near).2
        linarith
      dsimp only [z]
      split_ifs
      · rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; exact hb_u
      · rw [abs_of_nonpos (sub_nonpos.mpr hu.1), neg_sub]; exact hu_a
    have hz_pos : 0 < |z - u| := (half_pos hd₀_pos).trans hz_dist
    let t : ℝ := |v - u| / |z - u|
    have ht_nn : 0 ≤ t := div_nonneg (abs_nonneg _) hz_pos.le
    have ht_le : t ≤ 1 := (div_le_one hz_pos).mpr (huv_lt.le.trans hz_dist.le)
    have hv_conv : t * z + (1 - t) * u = v := by
      dsimp only [t, z]
      split_ifs with huv_le
      · rw [abs_of_nonneg (sub_nonneg.mpr huv_le), abs_of_nonneg (sub_nonneg.mpr hu.2)]
        have hbu_pos : 0 < b - u := by
          have : d₀ ≤ b - x₀ := min_le_right _ _
          have : u - x₀ < d₀ / 2 := (abs_lt.mp hu_near).2
          linarith
        field_simp [hbu_pos.ne']
        ring
      · have hvu_gt : v < u := lt_of_not_ge huv_le
        rw [abs_of_nonpos (sub_nonpos.mpr hvu_gt.le), abs_of_nonpos (sub_nonpos.mpr hu.1)]
        have hua_pos : 0 < u - a := by
          have : d₀ ≤ x₀ - a := min_le_left _ _
          have : -(d₀ / 2) < u - x₀ := (abs_lt.mp hu_near).1
          linarith
        have hneg : -(a - u) = u - a := by ring
        have hneg2 : -(v - u) = u - v := by ring
        rw [hneg, hneg2]
        field_simp [hua_pos.ne']
        ring
    have hconv := hf.2 z hz_mem u hu t ⟨ht_nn, ht_le⟩
    rw [hv_conv] at hconv
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal] at hconv
    have hη_le : (η (f z) (f u)).val ≤ Mη.val := hMη z hz_mem u hu
    have hterm_nonneg : 0 ≤ c * t * (1 - t) * (z - u) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hf.1 ht_nn) (sub_nonneg.mpr ht_le)) (sq_nonneg _)
    have h1 : (f v).val - (f u).val ≤ t * Mη.val := by
      have : t * (η (f z) (f u)).val ≤ t * Mη.val := mul_le_mul_of_nonneg_left hη_le ht_nn
      linarith
    have h2 : t * Mη.val ≤ t * K := by
      refine mul_le_mul_of_nonneg_left ?_ ht_nn
      have : 0 ≤ c * (b - a) ^ 2 := mul_nonneg hf.1 (sq_nonneg _)
      linarith
    have h3 : t * K ≤ K * |v - u| / (d₀ / 2) := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, mul_comm |v - u| K]
      exact div_le_div_of_nonneg_left (mul_nonneg hK_pos.le (abs_nonneg _))
        (half_pos hd₀_pos) hz_dist.le
    exact (h1.trans h2).trans h3
  have hstep_upper : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b →
      |u - x₀| < d₀ / 2 → |v - x₀| < d₀ / 2 →
      |v - u| < δ → (f v).val - (f u).val < ε := by
    intro u v hu hv hu_near _ huv_lt
    have huv_half : |v - u| < d₀ / 2 := huv_lt.trans_le (min_le_left _ _)
    have hup := hdiff_upper hu hv hu_near huv_half
    have hbd2 : |v - u| < (d₀ / 2) * (ε / K) := huv_lt.trans_le (min_le_right _ _)
    have hmul_lt : K * |v - u| / (d₀ / 2) < ε := by
      rw [div_lt_iff₀ (half_pos hd₀_pos)]
      calc
        K * |v - u| < K * ((d₀ / 2) * (ε / K)) := mul_lt_mul_of_pos_left hbd2 hK_pos
        _ = ε * (d₀ / 2) := by field_simp [hK_pos.ne']
    exact hup.trans_lt hmul_lt
  refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hx₀_ab : x₀ ∈ Icc a b := Ioo_subset_Icc_self hx₀
  have hx_ab : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hx₀_near : |x₀ - x₀| < d₀ / 2 := by simpa using half_pos hd₀_pos
  have hx_near : |x - x₀| < d₀ / 2 := hdist.trans_le (min_le_left _ _)
  have h1 : (f x).val - (f x₀).val < ε := hstep_upper hx₀_ab hx_ab hx₀_near hx_near hdist
  have h2 : (f x₀).val - (f x).val < ε := by
    rw [abs_sub_comm] at hdist
    exact hstep_upper hx_ab hx₀_ab hx_near hx₀_near hdist
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Any $f \in \eta$-$GSC_\alpha^c([a, b])$ with $\eta$ bounded above on
$f([a, b]) \times f([a, b])$ belongs to $I_x^{(\alpha)}[a, b]$ whenever $-1 < \alpha$ and
$a \le b$. -/
theorem IsGenStronglyEtaConvex.isLocalFracIntegrableOn {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c a b : ℝ}
    (hab : a ≤ b) (hf : IsGenStronglyEtaConvex f η c (Icc a b))
    {Mη : FractalReal α} (hMη : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) :
    IsLocalFracIntegrableOn α f a b := by
  have hint_ab : IsLocalFracIntegrable α f a b :=
    ⟨_, hasLocalFracIntegral_of_bdd_continuousOn_Ioo hα hab
      (hf.bddOn_Icc hab hMη) (hf.continuousOn_Ioo hab hMη)⟩
  exact hint_ab.isLocalFracIntegrableOn hab

/-! ### Theorem 2.4: Optimality condition at a minimum -/

/-- Optimality condition for a locally fractionally differentiable generalized strongly
$\eta$-convex function $f \in D_\alpha(I) \cap \eta$-$GSC_\alpha^c(I)$ on a convex subset
$I \subseteq \mathbb{R}$ with $0 < \alpha$: if $x \in I$ minimizes $f$ on $I$, then
$f^{(\alpha)}(x) \frac{(y - x)^\alpha}{\Gamma(1 + \alpha)} \ge 0$ and
$\eta(f(y), f(x)) \ge c^\alpha (y - x)^{2\alpha}$ for all $y \in I$. -/
theorem IsGenStronglyEtaConvex.eta_ge_modulus_of_isMinOn {α : ℝ} (hα : 0 < α)
    {f : ℝ → FractalReal α} {η : FractalReal α → FractalReal α → FractalReal α} {c : ℝ}
    {I : Set ℝ} (hI : Convex ℝ I)
    (hf : IsGenStronglyEtaConvex f η c I)
    (hf_diff : IsLocalFracDiffOn α 0 f I)
    {x : ℝ} (hx : x ∈ I) (hmin : IsMinOn f I x) :
    ∀ y ∈ I,
      (0 ≤ localFracDerivWithin α f I x *
          FractalReal.ofReal α (y - x) / FractalReal.ofReal α (Real.Gamma (1 + α))) ∧
        FractalReal.ofReal α c * (FractalReal.ofReal α (y - x)) ^ 2 ≤ η (f y) (f x) := by
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_ne : Real.Gamma (1 + α) ≠ 0 := hΓ_pos.ne'
  obtain ⟨f', hf'⟩ := hf_diff x hx
  have hf'_within : Tendsto (localFracSlope α f x) (𝓝[I \ {x}] x) (𝓝 f') := hf'
  intro y hy
  rcases eq_or_ne y x with rfl | hyx
  · refine ⟨by simp, ?_⟩
    simpa using hf.eta_self_nonneg hx
  · have hmem_path : ∀ t ∈ Ioc (0 : ℝ) 1, x + t * (y - x) ∈ I \ {x} := by
      intro t ht
      have hconv_pt : x + t * (y - x) = (1 - t) • x + t • y := by
        simp only [smul_eq_mul]; ring
      have hmem : x + t * (y - x) ∈ I := by
        rw [hconv_pt]
        exact hI hx hy (sub_nonneg.mpr ht.2) ht.1.le (by ring)
      have hne : x + t * (y - x) ≠ x := by
        intro heq
        have h0 : t * (y - x) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with ht0 | hyx0
        · exact ht.1.ne' ht0
        · exact hyx (sub_eq_zero.mp hyx0)
      exact ⟨hmem, hne⟩
    have hpath_tend : Tendsto (fun t : ℝ ↦ x + t * (y - x)) (𝓝[>] 0) (𝓝[I \ {x}] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous fun t : ℝ ↦ x + t * (y - x) := by fun_prop
        have htend : Tendsto (fun t : ℝ ↦ x + t * (y - x)) (𝓝 0) (𝓝 x) := by
          simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
        exact htend.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact hmem_path t ⟨ht.1, ht.2.le⟩
    have hf'_path : Tendsto (fun t : ℝ ↦ localFracSlope α f x (x + t * (y - x))) (𝓝[>] 0) (𝓝 f') :=
      hf'_within.comp hpath_tend
    have hquot_tend :
        Tendsto (fun t : ℝ ↦ (Real.Gamma (1 + α) • (f (x + t * (y - x)) - f x)) /
            FractalReal.ofReal α t)
          (𝓝[>] 0) (𝓝 (f' * FractalReal.ofReal α (y - x))) := by
      have heq : ∀ t : ℝ, (Real.Gamma (1 + α) • (f (x + t * (y - x)) - f x)) /
            FractalReal.ofReal α t =
          localFracSlope α f x (x + t * (y - x)) * FractalReal.ofReal α (y - x) := by
        intro t
        ext
        simp only [localFracSlope_def, FractalReal.val_div, FractalReal.val_smul,
          FractalReal.val_sub, FractalReal.val_ofReal, FractalReal.val_mul]
        have hxadd : x + t * (y - x) - x = t * (y - x) := by ring
        rw [hxadd]
        by_cases ht0 : t = 0
        · subst ht0; simp
        · have hyx0 : y - x ≠ 0 := sub_ne_zero.mpr hyx
          field_simp [ht0, hyx0]
      simp_rw [heq]
      exact hf'_path.mul tendsto_const_nhds
    have hslope_lim :
        Tendsto (fun t : ℝ ↦ (f (x + t * (y - x)) - f x) / FractalReal.ofReal α t)
          (𝓝[>] 0) (𝓝 (f' * FractalReal.ofReal α (y - x) /
            FractalReal.ofReal α (Real.Gamma (1 + α)))) := by
      have heq : ∀ t : ℝ, (f (x + t * (y - x)) - f x) / FractalReal.ofReal α t =
          ((Real.Gamma (1 + α) • (f (x + t * (y - x)) - f x)) / FractalReal.ofReal α t) /
            FractalReal.ofReal α (Real.Gamma (1 + α)) := by
        intro t
        ext
        simp only [FractalReal.val_div, FractalReal.val_smul, FractalReal.val_sub,
          FractalReal.val_ofReal]
        field_simp [hΓ_ne]
      simp_rw [heq]
      exact hquot_tend.div_const _
    have hne_bot : NeBot (𝓝[I \ {x}] x) := hpath_tend.neBot
    have hderiv_eq : localFracDerivWithin α f I x = f' :=
      HasLocalFracDerivWithinAt.localFracDerivWithin hne_bot hf'
    have h1 : 0 ≤ f' * FractalReal.ofReal α (y - x) /
        FractalReal.ofReal α (Real.Gamma (1 + α)) := by
      refine ge_of_tendsto hslope_lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmin_t : f x ≤ f (x + t * (y - x)) := hmin (hmem_path t ⟨ht.1, ht.2.le⟩).1
      have hnum : (0 : FractalReal α) ≤ f (x + t * (y - x)) - f x := sub_nonneg.mpr hmin_t
      have hden : (0 : FractalReal α) ≤ FractalReal.ofReal α t := ht.1.le
      exact div_nonneg hnum hden
    have h2 : f' * FractalReal.ofReal α (y - x) / FractalReal.ofReal α (Real.Gamma (1 + α)) ≤
        η (f y) (f x) - FractalReal.ofReal α c * (FractalReal.ofReal α (y - x)) ^ 2 := by
      have hright : Tendsto (fun t : ℝ ↦
            η (f y) (f x) - FractalReal.ofReal α c * FractalReal.ofReal α (1 - t) *
              (FractalReal.ofReal α (y - x)) ^ 2)
          (𝓝[>] 0)
          (𝓝 (η (f y) (f x) - FractalReal.ofReal α c * (FractalReal.ofReal α (y - x)) ^ 2)) := by
        have hcont : Continuous fun t : ℝ ↦
            η (f y) (f x) - FractalReal.ofReal α c * FractalReal.ofReal α (1 - t) *
              (FractalReal.ofReal α (y - x)) ^ 2 := by
          have : Continuous (fun t : ℝ ↦ FractalReal.ofReal α (1 - t)) :=
            (FractalReal.continuous_ofReal α).comp (continuous_const.sub continuous_id)
          exact continuous_const.sub ((continuous_const.mul this).mul continuous_const)
        have hval0 : η (f y) (f x) - FractalReal.ofReal α c * FractalReal.ofReal α (1 - 0) *
            (FractalReal.ofReal α (y - x)) ^ 2 =
            η (f y) (f x) - FractalReal.ofReal α c * (FractalReal.ofReal α (y - x)) ^ 2 := by
          simp
        rw [← hval0]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hslope_lim hright ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv := hf.2 y hy x hx t ⟨ht.1.le, ht.2.le⟩
      have hxconv : t * y + (1 - t) * x = x + t * (y - x) := by ring
      rw [hxconv] at hconv
      simp only [FractalReal.le_iff_val_le, FractalReal.val_div, FractalReal.val_sub,
        FractalReal.val_add, FractalReal.val_mul, FractalReal.val_pow, FractalReal.val_ofReal]
        at hconv ⊢
      have ht_pos : 0 < t := ht.1
      rw [div_le_iff₀ ht_pos]
      nlinarith
    rw [hderiv_eq]
    exact ⟨h1, sub_nonneg.mp (h1.trans h2)⟩

end Papers.arxiv_2004_06852
