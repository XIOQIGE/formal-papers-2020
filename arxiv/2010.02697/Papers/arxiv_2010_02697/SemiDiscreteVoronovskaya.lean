module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, "Semi-discrete
Grüss-Voronovskaya-type and Grüss-type estimates for Bernstein-Kantorovich polynomials",
arXiv:2010.02697 (v1), https://arxiv.org/abs/2010.02697v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/
public import PaperLib.Analysis.Approximation.BernsteinKantorovich.Basic
public import PaperLib.Analysis.Approximation.BernsteinKantorovich.Moments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Semi-Discrete Voronovskaya Estimates and Auxiliary Kernels for Bernstein–Kantorovich Polynomials

This module formalizes in Lean with standard Lean axioms the auxiliary moment kernels $F_n(x)$ and
$E_n(x, y)$, uniform $[0, 1]$ supremum-norm and $C^2([0, 1])$ product-differentiation rules, and
the semi-discrete quantitative Voronovskaya estimate for Bernstein–Kantorovich polynomials cited
from S. G. Gal (2020), *Results Math.* **75**(3), Art. 117, Corollary 4.1, which underpins the
proof of the semi-discrete Grüss–Voronovskaya theorem in `arXiv:2010.02697v1`.

## Main declarations
- `Papers.arxiv_2010_02697.bernsteinKantorovichF`,
  `Papers.arxiv_2010_02697.bernsteinKantorovichF_def`,
  `Papers.arxiv_2010_02697.bernsteinKantorovichF_eq_eval_sub_sq`,
  `Papers.arxiv_2010_02697.bernsteinKantorovichF_nonneg`,
  `Papers.arxiv_2010_02697.abs_bernsteinKantorovichF_le`,
  `Papers.arxiv_2010_02697.abs_bernsteinKantorovichF_le_div_nat`,
  `Papers.arxiv_2010_02697.isBigO_sSup_abs_bernsteinKantorovichF`: the variance kernel $F_n(x)$ of
  Section 2, its identity with the second central moment of `Polynomial.bernsteinKantorovich`, and
  its pointwise and uniform $\mathcal{O}(1 / n)$ bounds on $[0, 1]$.
- `Papers.arxiv_2010_02697.bernsteinKantorovichE`,
  `Papers.arxiv_2010_02697.bernsteinKantorovichE_def`,
  `Papers.arxiv_2010_02697.bernsteinKantorovichE_eq_add_F`,
  `Papers.arxiv_2010_02697.bernsteinKantorovichE_self`,
  `Papers.arxiv_2010_02697.abs_bernsteinKantorovichE_le`,
  `Papers.arxiv_2010_02697.abs_bernsteinKantorovichE_le_div_nat`,
  `Papers.arxiv_2010_02697.isBigO_sSup_abs_bernsteinKantorovichE`: the perturbed semi-discrete
  kernel $E_n(x, y)$ of Section 2 and its pointwise and uniform $\mathcal{O}(1 / n)$ bounds on
  $[0, 1] \times [0, 1]$.
- `Papers.arxiv_2010_02697.unitSupNorm`, `Papers.arxiv_2010_02697.unitSupNorm_def`,
  `Papers.arxiv_2010_02697.unitSupNorm_nonneg`,
  `Papers.arxiv_2010_02697.abs_le_unitSupNorm`, `Papers.arxiv_2010_02697.unitSupNorm_mul_le`,
  `Papers.arxiv_2010_02697.unitSupNorm_eq_norm_continuousMap`: uniform supremum norm $\|f\|$ on
  $[0, 1]$ and its agreement with the Banach algebra norm on `C(unitInterval, ℝ)` for continuous
  functions.
- `Papers.arxiv_2010_02697.contDiffOn_two_mul_Icc`,
  `Papers.arxiv_2010_02697.derivWithin_mul_Icc`,
  `Papers.arxiv_2010_02697.iteratedDerivWithin_two_mul_Icc`: closure of $C^2([0, 1])$ under
  pointwise multiplication and explicit first- and second-order Leibniz product rules on $[0, 1]$.
- `Papers.arxiv_2010_02697.abs_eval_bernsteinKantorovich_semiDiscrete_voronovskaya`: the
  semi-discrete quantitative Voronovskaya estimate for $K_n(h)(x)$ ($h \in C^2([0, 1])$,
  $n \in \mathbb{N}$, $x, y \in [0, 1]$, $x \ne y$) from Gal (2020), Corollary 4.1.

## Source correspondence
- `main.tex`, Section 2, lines 135–142: definitions of $E_n(x, y)$
  and $F_n(x)$ and uniform $\mathcal{O}(1 / n)$ bounds on $[0, 1]$.
- `main.tex`, Section 2, lines 154–173 ( proof):
  divided-difference notation $[x, y; f] = (f(x) - f(y)) / (x - y)$, uniform norm $\|f\|$, and the
  cited semi-discrete quantitative Voronovskaya estimate (Gal 2020, *Results Math.* **75**(3),
  Art. 117, Corollary 4.1) applied to $f g$, $f$, and $g$.

## Formalization Notes
None.
-/

@[expose] public section

open Filter _root_.Polynomial PaperLib.Polynomial Set
open scoped Topology unitInterval

namespace Papers.arxiv_2010_02697

section Kernels

/-- The Bernstein–Kantorovich second-central-moment kernel
$F_n(x) = \frac{1}{(n + 1)^2} \bigl(x (1 - x) (n - 1) + \frac{1}{3}\bigr)$ from Section 2 of
`arXiv:2010.02697v1`. -/
noncomputable def bernsteinKantorovichF (n : ℕ) (x : ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3)

/-- Definitional equation for `Polynomial.bernsteinKantorovichF`. -/
lemma bernsteinKantorovichF_def (n : ℕ) (x : ℝ) :
    bernsteinKantorovichF n x =
      (1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) :=
  rfl

/-- `bernsteinKantorovichF n x` equals the second central moment
`(bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x`. -/
theorem bernsteinKantorovichF_eq_eval_sub_sq (n : ℕ) (x : ℝ) :
    bernsteinKantorovichF n x =
      (bernsteinKantorovich n (fun t ↦ (t - x) ^ 2)).eval x := by
  rw [bernsteinKantorovichF_def, eval_bernsteinKantorovich_sub_sq, one_div_mul_eq_div]

/-- Nonnegativity of `bernsteinKantorovichF n x` for all `n : ℕ` and `x ∈ Set.Icc (0 : ℝ) 1`. -/
theorem bernsteinKantorovichF_nonneg {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinKantorovichF n x := by
  rw [bernsteinKantorovichF_eq_eval_sub_sq]
  exact eval_bernsteinKantorovich_nonneg (fun t _ ↦ sq_nonneg (t - x)) hx

/-- Upper bound `bernsteinKantorovichF n x ≤ 1 / (3 * (n + 1))` on `Set.Icc (0 : ℝ) 1`. -/
theorem bernsteinKantorovichF_le {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinKantorovichF n x ≤ 1 / (3 * ((n : ℝ) + 1)) := by
  rw [bernsteinKantorovichF_eq_eval_sub_sq]
  exact eval_bernsteinKantorovich_sub_sq_le_one_div_three hx

/-- Uniform bound `|bernsteinKantorovichF n x| ≤ 1 / (3 * (n + 1))` for all `n : ℕ` and
`x ∈ Set.Icc (0 : ℝ) 1`. -/
theorem abs_bernsteinKantorovichF_le {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinKantorovichF n x| ≤ 1 / (3 * ((n : ℝ) + 1)) := by
  rw [abs_of_nonneg (bernsteinKantorovichF_nonneg hx)]
  exact bernsteinKantorovichF_le hx

/-- Explicit uniform `1 / n` bound `|bernsteinKantorovichF n x| ≤ (1 / 3) * (1 / n)` for all
`n ≥ 1` and `x ∈ Set.Icc (0 : ℝ) 1`. -/
theorem abs_bernsteinKantorovichF_le_div_nat {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinKantorovichF n x| ≤ (1 / 3 : ℝ) * (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  refine (abs_bernsteinKantorovichF_le hx).trans ?_
  rw [one_div_mul_one_div_rev, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Uniform asymptotic bound `sup_{x ∈ [0, 1]} |F_n(x)| = O(1 / n)` as `n → ∞`. -/
theorem isBigO_sSup_abs_bernsteinKantorovichF :
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ sSup ((fun x ↦ |bernsteinKantorovichF n x|) '' Set.Icc (0 : ℝ) 1))
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 3, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsup_nonneg :
      0 ≤ sSup ((fun x ↦ |bernsteinKantorovichF n x|) '' Set.Icc (0 : ℝ) 1) :=
    Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _
  rw [Real.norm_of_nonneg hsup_nonneg, Real.norm_of_nonneg (by positivity)]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨x, hx, rfl⟩
  exact abs_bernsteinKantorovichF_le_div_nat hn hx

/-- The semi-discrete perturbed Voronovskaya kernel
$E_n(x, y) = \frac{1}{(n + 1)^2} \bigl(x (1 - x) (n - 1) + \frac{1}{3}\bigr) +
(x - y) \frac{1 - 2 x}{2 (n + 1)}$ from Section 2 of `arXiv:2010.02697v1`. -/
noncomputable def bernsteinKantorovichE (n : ℕ) (x y : ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) +
    (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1)))

/-- Definitional equation for `Polynomial.bernsteinKantorovichE`. -/
lemma bernsteinKantorovichE_def (n : ℕ) (x y : ℝ) :
    bernsteinKantorovichE n x y =
      (1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) +
        (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) :=
  rfl

/-- Decomposition `E_n(x, y) = F_n(x) + (x - y) * ((1 - 2 * x) / (2 * (n + 1)))`. -/
theorem bernsteinKantorovichE_eq_add_F (n : ℕ) (x y : ℝ) :
    bernsteinKantorovichE n x y =
      bernsteinKantorovichF n x + (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) :=
  rfl

/-- On the diagonal `y = x`, `bernsteinKantorovichE n x x` reduces to `bernsteinKantorovichF n x`.
-/
@[simp, grind =]
theorem bernsteinKantorovichE_self (n : ℕ) (x : ℝ) :
    bernsteinKantorovichE n x x = bernsteinKantorovichF n x := by
  simp [bernsteinKantorovichE_eq_add_F]

/-- Uniform bound `|bernsteinKantorovichE n x y| ≤ 5 / (6 * (n + 1))` for all `n : ℕ` and
`x, y ∈ Set.Icc (0 : ℝ) 1`. -/
theorem abs_bernsteinKantorovichE_le {n : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinKantorovichE n x y| ≤ 5 / (6 * ((n : ℝ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have h12x : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdrift : |(x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1)))| ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
    have hprod : |x - y| * |1 - 2 * x| ≤ 1 := by
      simpa using mul_le_mul hxy h12x (abs_nonneg _) zero_le_one
    calc
      |x - y| * (|1 - 2 * x| / (2 * ((n : ℝ) + 1)))
        = (|x - y| * |1 - 2 * x|) / (2 * ((n : ℝ) + 1)) := (mul_div_assoc _ _ _).symm
      _ ≤ 1 / (2 * ((n : ℝ) + 1)) := div_le_div_of_nonneg_right hprod (by positivity)
  rw [bernsteinKantorovichE_eq_add_F]
  calc
    |bernsteinKantorovichF n x + (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1)))|
      ≤ |bernsteinKantorovichF n x| + |(x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1)))| :=
        abs_add_le _ _
    _ ≤ 1 / (3 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) :=
        add_le_add (abs_bernsteinKantorovichF_le hx) hdrift
    _ = 5 / (6 * ((n : ℝ) + 1)) := by field_simp [hn1.ne']; ring

/-- Explicit uniform `1 / n` bound `|bernsteinKantorovichE n x y| ≤ (5 / 6) * (1 / n)` for all
`n ≥ 1` and `x, y ∈ Set.Icc (0 : ℝ) 1`. -/
theorem abs_bernsteinKantorovichE_le_div_nat {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinKantorovichE n x y| ≤ (5 / 6 : ℝ) * (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  refine (abs_bernsteinKantorovichE_le hx hy).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Uniform asymptotic bound `sup_{(x, y) ∈ [0, 1]²} |E_n(x, y)| = O(1 / n)` as `n → ∞`. -/
theorem isBigO_sSup_abs_bernsteinKantorovichE :
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ sSup ((fun p : ℝ × ℝ ↦ |bernsteinKantorovichE n p.1 p.2|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5 / 6, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsup_nonneg :
      0 ≤ sSup ((fun p : ℝ × ℝ ↦ |bernsteinKantorovichE n p.1 p.2|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _
  rw [Real.norm_of_nonneg hsup_nonneg, Real.norm_of_nonneg (by positivity)]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact abs_bernsteinKantorovichE_le_div_nat hn hx hy

end Kernels

section UniformNormAndLeibniz

/-- Uniform supremum norm $\|f\| = \sup_{t \in [0, 1]} |f(t)|$ of a real-valued function on
`Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitSupNorm (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |f t|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional equation for `Polynomial.unitSupNorm`. -/
lemma unitSupNorm_def (f : ℝ → ℝ) :
    unitSupNorm f = sSup ((fun t ↦ |f t|) '' Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Nonnegativity of `unitSupNorm f` for every `f : ℝ → ℝ`. -/
theorem unitSupNorm_nonneg (f : ℝ → ℝ) : 0 ≤ unitSupNorm f :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _

/-- Pointwise bound `|f x| ≤ unitSupNorm f` for `x ∈ Set.Icc (0 : ℝ) 1` when `f` is continuous on
`Set.Icc (0 : ℝ) 1`. -/
theorem abs_le_unitSupNorm {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |f x| ≤ unitSupNorm f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Submultiplicativity `unitSupNorm (f * g) ≤ unitSupNorm f * unitSupNorm g` for functions
continuous on `Set.Icc (0 : ℝ) 1`. -/
theorem unitSupNorm_mul_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    unitSupNorm (f * g) ≤ unitSupNorm f * unitSupNorm g := by
  rw [unitSupNorm_def]
  refine Real.sSup_le ?_ (mul_nonneg (unitSupNorm_nonneg f) (unitSupNorm_nonneg g))
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (abs_le_unitSupNorm hf ht) (abs_le_unitSupNorm hg ht)
    (abs_nonneg _) (unitSupNorm_nonneg f)

/-- For `f` continuous on `Set.Icc (0 : ℝ) 1`, `unitSupNorm f` agrees with the supremum norm on
`C(unitInterval, ℝ)`. -/
theorem unitSupNorm_eq_norm_continuousMap {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    unitSupNorm f = ‖(⟨unitInterval.domRestrict f, hf.domRestrict⟩ : C(unitInterval, ℝ))‖ := by
  let F : C(unitInterval, ℝ) := ⟨unitInterval.domRestrict f, hf.domRestrict⟩
  refine le_antisymm ?_ ?_
  · rw [unitSupNorm_def]
    refine Real.sSup_le ?_ (norm_nonneg F)
    rintro _ ⟨t, ht, rfl⟩
    simpa [F] using F.norm_coe_le_norm ⟨t, ht⟩
  · refine (ContinuousMap.norm_le F (unitSupNorm_nonneg f)).mpr fun x ↦ ?_
    simpa [F, Real.norm_eq_abs] using abs_le_unitSupNorm hf x.2

/-- Pointwise multiplication preserves `ContDiffOn ℝ 2 · (Set.Icc (0 : ℝ) 1)`. -/
theorem contDiffOn_two_mul_Icc {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (f * g) (Set.Icc (0 : ℝ) 1) :=
  hf.mul hg

/-- First-order Leibniz product rule for `derivWithin · (Set.Icc (0 : ℝ) 1)` on `C²([0, 1])`. -/
theorem derivWithin_mul_Icc {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (f * g) (Set.Icc (0 : ℝ) 1) x =
      derivWithin f (Set.Icc (0 : ℝ) 1) x * g x + f x * derivWithin g (Set.Icc (0 : ℝ) 1) x :=
  derivWithin_mul ((hf.differentiableOn (by norm_num)) x hx)
    ((hg.differentiableOn (by norm_num)) x hx)

/-- Second-order Leibniz product rule for `iteratedDerivWithin 2 · (Set.Icc (0 : ℝ) 1)` on
`C²([0, 1])`. -/
theorem iteratedDerivWithin_two_mul_Icc {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (f * g) (Set.Icc (0 : ℝ) 1) x =
      iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) x * g x +
        2 * derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x +
        f x * iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) 1) x := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [iteratedDerivWithin_mul hx huniq (hf x hx) (hg x hx)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.sub_zero, Nat.reduceSub, Nat.cast_one,
    Nat.cast_ofNat, iteratedDerivWithin_zero, iteratedDerivWithin_one]
  ring

end UniformNormAndLeibniz

section SemiDiscreteVoronovskaya

private lemma exists_quadratic_lagrange_diff_Icc {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Icc (0 : ℝ) 1)) {x t : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ξ ∈ Set.uIcc x t,
      h t - h x - derivWithin h (Set.Icc (0 : ℝ) 1) x * (t - x) -
          iteratedDerivWithin 2 h (Set.Icc (0 : ℝ) 1) x / 2 * (t - x) ^ 2 =
        (iteratedDerivWithin 2 h (Set.Icc (0 : ℝ) 1) ξ -
            iteratedDerivWithin 2 h (Set.Icc (0 : ℝ) 1) x) / 2 * (t - x) ^ 2 := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  let h1 : ℝ → ℝ := derivWithin h S
  let h2 : ℝ → ℝ := iteratedDerivWithin 2 h S
  have hh1_cont : ContinuousOn h1 S := by
    simpa only [h1, S, iteratedDerivWithin_one] using
      hh.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  have hh1_diff : DifferentiableOn ℝ h1 S := by
    simpa only [h1, S, iteratedDerivWithin_one] using
      hh.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  have hh_diff : DifferentiableOn ℝ h S := hh.differentiableOn (by norm_num)
  have hderiv_h : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h1 u) u := fun u hu ↦ by
    have huS : u ∈ S := Set.Ioo_subset_Icc_self hu
    exact (hh_diff u huS).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hderiv_h1 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h1 (h2 u) u := fun u hu ↦ by
    have huS : u ∈ S := Set.Ioo_subset_Icc_self hu
    have hd := (hh1_diff u huS).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have heq : derivWithin h1 S u = h2 u := by
      dsimp [h1, h2]
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rwa [heq] at hd
  let φ : ℝ → ℝ := fun u ↦ h u - h x - h1 x * (u - x) - h2 x / 2 * (u - x) ^ 2
  let φ' : ℝ → ℝ := fun u ↦ h1 u - h1 x - h2 x * (u - x)
  let ψ : ℝ → ℝ := fun u ↦ (u - x) ^ 2
  let ψ' : ℝ → ℝ := fun u ↦ 2 * (u - x)
  have hφ_cont : ContinuousOn φ S :=
    (((hh.continuousOn.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := fun u ↦ by
    have hsub : HasDerivAt (fun v : ℝ ↦ v - x) 1 u := by
      simpa using (hasDerivAt_id u).sub_const x
    convert hsub.mul hsub using 1
    · ext v; simp [ψ, sq]
    · dsimp [ψ']; ring
  have hφ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' u) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ h1 x * (u - x)) (h1 x * 1) u :=
      ((hasDerivAt_id u).sub_const x).const_mul (h1 x)
    have hd2 : HasDerivAt (fun u : ℝ ↦ h2 x / 2 * (u - x) ^ 2)
        (h2 x / 2 * ψ' u) u := (hψ_deriv u).const_mul (h2 x / 2)
    convert (((hderiv_h u hu).sub_const (h x)).sub hd1).sub hd2 using 1
    dsimp [φ', ψ']
    ring
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hsub_Ioo : Set.Ioo x t ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
      ⟨hx.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
    have hsub_Icc : Set.Icc x t ⊆ S := Set.Icc_subset_Icc hx.1 ht.2
    obtain ⟨c, hc, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hlt (hφ_cont.mono hsub_Icc)
      (fun u hu ↦ hφ_deriv u (hsub_Ioo hu)) ψ ψ'
      (((continuous_id.sub continuous_const).pow 2).continuousOn) (fun u _ ↦ hψ_deriv u)
    have hcx : x < c := hc.1
    have hsub_xc : Set.Icc x c ⊆ S := Set.Icc_subset_Icc hx.1 (hc.2.le.trans ht.2)
    have hsub_xc_Ioo : Set.Ioo x c ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
      ⟨hx.1.trans_lt hu.1, hu.2.trans (hc.2.trans_le ht.2)⟩
    have hφ'_cont : ContinuousOn φ' (Set.Icc x c) :=
      ((hh1_cont.mono hsub_xc).sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hφ'_deriv : ∀ u ∈ Set.Ioo x c, HasDerivAt φ' (h2 u - h2 x) u := fun u hu ↦ by
      have hd_lin : HasDerivAt (fun u : ℝ ↦ h2 x * (u - x)) (h2 x * 1) u :=
        ((hasDerivAt_id u).sub_const x).const_mul (h2 x)
      convert ((hderiv_h1 u (hsub_xc_Ioo hu)).sub_const (h1 x)).sub hd_lin using 1
      ring
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ' (fun u ↦ h2 u - h2 x) hcx hφ'_cont
      hφ'_deriv
    refine ⟨ξ, by rw [Set.uIcc_of_le hlt.le]; exact ⟨hξ.1.le, hξ.2.le.trans hc.2.le⟩, ?_⟩
    have hφx : φ x = 0 := by simp [φ]
    have hψx : ψ x = 0 := by simp [ψ]
    have hφ'x : φ' x = 0 := by simp [φ']
    have hcx_ne : c - x ≠ 0 := sub_ne_zero.mpr hcx.ne'
    have hφ'c : φ' c = (h2 ξ - h2 x) * (c - x) := by
      rw [hφ'x, sub_zero, eq_div_iff hcx_ne] at hξ_eq
      exact hξ_eq.symm
    rw [hφx, hψx, sub_zero, sub_zero, hφ'c] at hc_eq
    dsimp [ψ, ψ'] at hc_eq
    have hcancel : 2 * (φ t) = (h2 ξ - h2 x) * (t - x) ^ 2 :=
      mul_right_cancel₀ hcx_ne (by linear_combination -hc_eq)
    dsimp [φ, h1, h2, S] at hcancel ⊢
    linarith
  · refine ⟨x, Set.left_mem_uIcc, ?_⟩
    simp
  · have hsub_Ioo : Set.Ioo t x ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
      ⟨ht.1.trans_lt hu.1, hu.2.trans_le hx.2⟩
    have hsub_Icc : Set.Icc t x ⊆ S := Set.Icc_subset_Icc ht.1 hx.2
    obtain ⟨c, hc, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hgt (hφ_cont.mono hsub_Icc)
      (fun u hu ↦ hφ_deriv u (hsub_Ioo hu)) ψ ψ'
      (((continuous_id.sub continuous_const).pow 2).continuousOn) (fun u _ ↦ hψ_deriv u)
    have hcx : c < x := hc.2
    have hsub_cx : Set.Icc c x ⊆ S := Set.Icc_subset_Icc (ht.1.trans hc.1.le) hx.2
    have hsub_cx_Ioo : Set.Ioo c x ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
      ⟨(ht.1.trans_lt hc.1).trans hu.1, hu.2.trans_le hx.2⟩
    have hφ'_cont : ContinuousOn φ' (Set.Icc c x) :=
      ((hh1_cont.mono hsub_cx).sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hφ'_deriv : ∀ u ∈ Set.Ioo c x, HasDerivAt φ' (h2 u - h2 x) u := fun u hu ↦ by
      have hd_lin : HasDerivAt (fun u : ℝ ↦ h2 x * (u - x)) (h2 x * 1) u :=
        ((hasDerivAt_id u).sub_const x).const_mul (h2 x)
      convert ((hderiv_h1 u (hsub_cx_Ioo hu)).sub_const (h1 x)).sub hd_lin using 1
      ring
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ' (fun u ↦ h2 u - h2 x) hcx hφ'_cont
      hφ'_deriv
    refine ⟨ξ, by rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le]; exact ⟨hc.1.le.trans hξ.1.le, hξ.2.le⟩,
      ?_⟩
    have hφx : φ x = 0 := by simp [φ]
    have hψx : ψ x = 0 := by simp [ψ]
    have hφ'x : φ' x = 0 := by simp [φ']
    have hxc_ne : x - c ≠ 0 := sub_ne_zero.mpr hcx.ne'
    have hφ'c : φ' c = (h2 ξ - h2 x) * (c - x) := by
      rw [hφ'x, zero_sub, eq_div_iff hxc_ne] at hξ_eq
      linarith
    rw [hφx, hψx, zero_sub, zero_sub, hφ'c] at hc_eq
    dsimp [ψ, ψ'] at hc_eq
    have hcancel : 2 * (φ t) = (h2 ξ - h2 x) * (t - x) ^ 2 :=
      mul_right_cancel₀ hxc_ne (by linear_combination -hc_eq)
    dsimp [φ, h1, h2, S] at hcancel ⊢
    linarith

/-- **Semi-discrete quantitative Voronovskaya estimate for Bernstein–Kantorovich polynomials**
(S. G. Gal, *Results Math.* **75**(3), Art. 117 (2020), Corollary 4.1, specialized to $K_n$ in the
proof of Theorem 2.1 of `arXiv:2010.02697v1`): for every $h \in C^2([0, 1])$, $n \in \mathbb{N}$,
and distinct $x, y \in [0, 1]$, replacing $h'(x)$ in the Voronovskaya expansion by the divided
difference $[x, y; h] = (h(x) - h(y)) / (x - y)$ shifts the second-order coefficient from $F_n(x)$
to $E_n(x, y)$ with quantitative remainder controlled by the uniform modulus of continuity of
$h''$ at scale $|x - y| + 2 \sqrt{6} / \sqrt{n + 1}$. -/
theorem abs_eval_bernsteinKantorovich_semiDiscrete_voronovskaya {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Icc (0 : ℝ) 1)) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    |((bernsteinKantorovich n h).eval x - h x -
        (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * ((h x - h y) / (x - y))) -
      bernsteinKantorovichE n x y *
        (iteratedDerivWithin 2 h (Set.Icc (0 : ℝ) 1) x / 2)| ≤
      ((1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) +
        |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1)))) *
      Metric.modulusOfContinuityOn (iteratedDerivWithin 2 h (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) (|x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  let h1 : ℝ → ℝ := derivWithin h S
  let h2 : ℝ → ℝ := iteratedDerivWithin 2 h S
  have hh2_cont : ContinuousOn h2 S := hh.continuousOn_iteratedDerivWithin le_rfl huniq
  have hbdd : Bornology.IsBounded (h2 '' S) :=
    (isCompact_Icc.image_of_continuousOn hh2_cont).isBounded
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ₀ : ℝ := 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)
  let δ : ℝ := |x - y| + δ₀
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ δ := le_add_of_nonneg_left (abs_nonneg _)
  have hδ₀_sq : δ₀ ^ 2 = 24 / ((n : ℝ) + 1) := by
    dsimp [δ₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn1_pos.le]
    norm_num
  let ω : ℝ := Metric.modulusOfContinuityOn h2 S δ
  have hω_nonneg : 0 ≤ ω := Metric.modulusOfContinuityOn_nonneg h2 S δ
  let R : ℝ → ℝ := fun t ↦ h t - h x - h1 x * (t - x) - (h2 x / 2) * (t - x) ^ 2
  have hR_bound : ∀ t ∈ S,
      |R t| ≤ (1 / 2) * ((t - x) ^ 2 + ((n : ℝ) + 1) / 24 * (t - x) ^ 4) * ω := fun t ht ↦ by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_quadratic_lagrange_diff_Icc hh hx ht
    have hξS : ξ ∈ S := Set.uIcc_subset_Icc hx ht hξ_mem
    have hξx_le : |ξ - x| ≤ |t - x| := by
      rcases le_total x t with hle | hle
      · rw [Set.uIcc_of_le hle] at hξ_mem
        rw [abs_of_nonneg (sub_nonneg.mpr hξ_mem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hξ_mem.2]
      · rw [Set.uIcc_comm, Set.uIcc_of_le hle] at hξ_mem
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ_mem.2),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hξ_mem.1]
    have hmod0 : |h2 ξ - h2 x| ≤ (1 + |ξ - x| ^ 2 / δ₀ ^ 2) * ω := by
      have h1 := Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn
        (convex_Icc (0 : ℝ) 1) hbdd hξS hx hδ₀_pos
      simp only [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Metric.modulusOfContinuityOn_mono hbdd hδ₀_le) (by positivity))
    have hmod_t : |h2 ξ - h2 x| ≤ (1 + ((n : ℝ) + 1) / 24 * (t - x) ^ 2) * ω := by
      have hsq : |ξ - x| ^ 2 ≤ (t - x) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hξx_le 2
      have hdiv : |ξ - x| ^ 2 / δ₀ ^ 2 ≤ ((n : ℝ) + 1) / 24 * (t - x) ^ 2 := by
        calc
          |ξ - x| ^ 2 / δ₀ ^ 2 ≤ (t - x) ^ 2 / δ₀ ^ 2 :=
            div_le_div_of_nonneg_right hsq (sq_nonneg δ₀)
          _ = ((n : ℝ) + 1) / 24 * (t - x) ^ 2 := by
            rw [hδ₀_sq]; field_simp [hn1_pos.ne']
      exact hmod0.trans (mul_le_mul_of_nonneg_right (by linarith) hω_nonneg)
    have hRt_eq : R t = (h2 ξ - h2 x) / 2 * (t - x) ^ 2 := hξ_eq
    rw [hRt_eq, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (t - x))]
    have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [habs2]
    calc
      |h2 ξ - h2 x| / 2 * (t - x) ^ 2
        ≤ ((1 + ((n : ℝ) + 1) / 24 * (t - x) ^ 2) * ω) / 2 * (t - x) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmod_t zero_le_two) (sq_nonneg _)
      _ = (1 / 2) * ((t - x) ^ 2 + ((n : ℝ) + 1) / 24 * (t - x) ^ 4) * ω := by ring
  have hh_int : MeasureTheory.IntegrableOn h S := hh.continuousOn.integrableOn_Icc
  have hc_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ h x) S :=
    continuous_const.integrableOn_Icc
  have hl_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ h1 x * (t - x)) S :=
    (continuous_const.mul (continuous_id.sub continuous_const)).integrableOn_Icc
  have hq_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (h2 x / 2) * (t - x) ^ 2) S :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).integrableOn_Icc
  have hR_int : MeasureTheory.IntegrableOn R S := ((hh_int.sub hc_int).sub hl_int).sub hq_int
  have hR_abs_int : MeasureTheory.IntegrableOn (fun t ↦ |R t|) S := by
    simpa only [MeasureTheory.IntegrableOn, Real.norm_eq_abs] using hR_int.norm
  have hm2_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t - x) ^ 2) S :=
    ((continuous_id.sub continuous_const).pow 2).integrableOn_Icc
  have hm4_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ((n : ℝ) + 1) / 24 * (t - x) ^ 4) S :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 4)).integrableOn_Icc
  have hmaj_int : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (1 / 2 * ω) * ((t - x) ^ 2 + ((n : ℝ) + 1) / 24 * (t - x) ^ 4)) S :=
    (hm2_int.add hm4_int).const_mul (1 / 2 * ω)
  have hR_eval_eq :
      (bernsteinKantorovich n R).eval x =
        (bernsteinKantorovich n h).eval x - h x -
          h1 x * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) -
          bernsteinKantorovichF n x * (h2 x / 2) := by
    have hdecomp : h = (((fun _ ↦ h x) + fun t ↦ h1 x * (t - x)) +
        fun t ↦ (h2 x / 2) * (t - x) ^ 2) + R := by ext t; simp [R]
    have heval : (bernsteinKantorovich n h).eval x =
        h x + h1 x * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) +
          (h2 x / 2) * bernsteinKantorovichF n x + (bernsteinKantorovich n R).eval x := by
      nth_rw 1 [hdecomp]
      rw [bernsteinKantorovich_add ((hc_int.add hl_int).add hq_int) hR_int,
        bernsteinKantorovich_add (hc_int.add hl_int) hq_int,
        bernsteinKantorovich_add hc_int hl_int,
        bernsteinKantorovich_const, bernsteinKantorovich_const_mul,
        bernsteinKantorovich_const_mul, eval_add, eval_add, eval_add, eval_C, eval_mul, eval_C,
        eval_mul, eval_C, eval_bernsteinKantorovich_sub_one,
        ← bernsteinKantorovichF_eq_eval_sub_sq]
    linarith
  have hKR_le : |(bernsteinKantorovich n R).eval x| ≤ bernsteinKantorovichF n x * ω := by
    have hmono := (abs_eval_bernsteinKantorovich_le (n := n) hR_int hx).trans
      (eval_bernsteinKantorovich_mono hR_abs_int hmaj_int
        (fun t ht ↦ (hR_bound t ht).trans_eq (by ring)) hx)
    have hmaj_eval :
        (bernsteinKantorovich n
          (fun t : ℝ ↦ (1 / 2 * ω) * ((t - x) ^ 2 + ((n : ℝ) + 1) / 24 * (t - x) ^ 4))).eval x =
          (1 / 2 * ω) * (bernsteinKantorovichF n x +
            ((n : ℝ) + 1) / 24 * (bernsteinKantorovich n (fun t ↦ (t - x) ^ 4)).eval x) := by
      have hsum_fn :
          (fun t : ℝ ↦ (t - x) ^ 2 + ((n : ℝ) + 1) / 24 * (t - x) ^ 4) =
            (fun t ↦ (t - x) ^ 2) + fun t ↦ ((n : ℝ) + 1) / 24 * (t - x) ^ 4 := rfl
      rw [bernsteinKantorovich_const_mul, hsum_fn, bernsteinKantorovich_add hm2_int hm4_int,
        bernsteinKantorovich_const_mul, eval_mul, eval_C, eval_add, eval_mul, eval_C,
        ← bernsteinKantorovichF_eq_eval_sub_sq]
    have hfour_le :
        ((n : ℝ) + 1) / 24 * (bernsteinKantorovich n (fun t ↦ (t - x) ^ 4)).eval x ≤
          bernsteinKantorovichF n x := by
      have h24 := mul_eval_bernsteinKantorovich_sub_pow_four_le (n := n) hx
      rw [← bernsteinKantorovichF_eq_eval_sub_sq] at h24
      linarith
    rw [hmaj_eval] at hmono
    exact hmono.trans (by nlinarith)
  obtain ⟨ξ_y, hξ_y_mem, hξ_y_eq⟩ := exists_quadratic_lagrange_diff_Icc hh hx hy
  have hξ_yS : ξ_y ∈ S := Set.uIcc_subset_Icc hx hy hξ_y_mem
  have hξ_y_dist : dist ξ_y x ≤ δ := by
    have hle : |ξ_y - x| ≤ |x - y| := by
      rcases le_total x y with hxy_le | hyx_le
      · rw [Set.uIcc_of_le hxy_le] at hξ_y_mem
        rw [abs_of_nonneg (sub_nonneg.mpr hξ_y_mem.1), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hxy_le)]
        linarith [hξ_y_mem.2]
      · rw [Set.uIcc_comm, Set.uIcc_of_le hyx_le] at hξ_y_mem
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ_y_mem.2),
          abs_of_nonneg (sub_nonneg.mpr hyx_le)]
        linarith [hξ_y_mem.1]
    rw [Real.dist_eq]
    linarith [hδ₀_pos]
  have hmod_y : |h2 ξ_y - h2 x| ≤ ω := by
    simpa only [Real.norm_eq_abs] using
      Metric.norm_sub_le_modulusOfContinuityOn hbdd hξ_yS hx hξ_y_dist
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hdiv_diff :
      (h x - h y) / (x - y) - h1 x + (x - y) * (h2 x / 2) =
        -(x - y) * ((h2 ξ_y - h2 x) / 2) := by
    have hmul :
        ((h x - h y) / (x - y) - h1 x + (x - y) * (h2 x / 2)) * (x - y) ^ 2 =
          (-(x - y) * ((h2 ξ_y - h2 x) / 2)) * (x - y) ^ 2 := by
      have hdiv_cancel : (h x - h y) / (x - y) * (x - y) = h x - h y :=
        div_mul_cancel₀ _ hxy_ne
      have h1 :
          ((h x - h y) / (x - y) - h1 x + (x - y) * (h2 x / 2)) * (x - y) ^ 2 =
            -(x - y) * (h y - h x - h1 x * (y - x) - h2 x / 2 * (y - x) ^ 2) := by
        calc
          ((h x - h y) / (x - y) - h1 x + (x - y) * (h2 x / 2)) * (x - y) ^ 2
            = ((h x - h y) / (x - y) * (x - y) - h1 x * (x - y) +
                (x - y) ^ 2 * (h2 x / 2)) * (x - y) := by ring
          _ = (h x - h y - h1 x * (x - y) + (x - y) ^ 2 * (h2 x / 2)) * (x - y) := by
                rw [hdiv_cancel]
          _ = -(x - y) * (h y - h x - h1 x * (y - x) - h2 x / 2 * (y - x) ^ 2) := by ring
      rw [h1]
      dsimp [h1, h2, S]
      rw [hξ_y_eq]
      ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hxy_ne) hmul
  have hlhs_decomp :
      ((bernsteinKantorovich n h).eval x - h x -
          (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * ((h x - h y) / (x - y))) -
        bernsteinKantorovichE n x y * (h2 x / 2) =
      (bernsteinKantorovich n R).eval x +
        (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * ((x - y) * ((h2 ξ_y - h2 x) / 2)) := by
    have hstep :
        ((bernsteinKantorovich n h).eval x - h x -
            (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * ((h x - h y) / (x - y))) -
          bernsteinKantorovichE n x y * (h2 x / 2) =
        (bernsteinKantorovich n R).eval x -
          (1 - 2 * x) / (2 * ((n : ℝ) + 1)) *
            ((h x - h y) / (x - y) - h1 x + (x - y) * (h2 x / 2)) := by
      rw [hR_eval_eq, bernsteinKantorovichE_eq_add_F]
      ring
    rw [hstep, hdiv_diff]
    ring
  have hsecond_le :
      |(1 - 2 * x) / (2 * ((n : ℝ) + 1)) * ((x - y) * ((h2 ξ_y - h2 x) / 2))| ≤
        |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))) * ω := by
    have h12x : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsqrt_le : Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) := by
      have hrhs_nn : 0 ≤ 4 * ((n : ℝ) + 1) := by positivity
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_sq hrhs_nn]
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    have hcoeff_le : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) hsqrt_le
    calc
      |(1 - 2 * x) / (2 * ((n : ℝ) + 1)) * ((x - y) * ((h2 ξ_y - h2 x) / 2))|
        = |((1 - 2 * x) * (x - y) * (h2 ξ_y - h2 x)) / (4 * ((n : ℝ) + 1))| := by
            congr 1; field_simp [hn1_pos.ne']; ring
      _ = (|1 - 2 * x| / (4 * ((n : ℝ) + 1))) * |x - y| * |h2 ξ_y - h2 x| := by
            rw [abs_div, abs_mul, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 4 * ((n : ℝ) + 1))]
            ring
      _ ≤ (1 / (4 * ((n : ℝ) + 1))) * |x - y| * ω := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right h12x (by positivity)) (abs_nonneg _))
              hmod_y (abs_nonneg _) (by positivity)
      _ ≤ (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))) * |x - y| * ω :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)) hω_nonneg
      _ = |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))) * ω := by ring
  rw [hlhs_decomp]
  refine ((abs_add_le _ _).trans (add_le_add hKR_le hsecond_le)).trans_eq ?_
  rw [bernsteinKantorovichF_def]
  ring

end SemiDiscreteVoronovskaya

end Papers.arxiv_2010_02697
