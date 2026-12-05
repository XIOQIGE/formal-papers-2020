module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky and Dylan Phung,
   "Remarks on results by Müger and Tuset on the moments of polynomials",
   arXiv:2011.06344 (v1), https://arxiv.org/abs/2011.06344. Original paper copyright (c) 2020
   Greg Markowsky and Dylan Phung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Moments.Basic

import PaperLib.Analysis.Polynomial.Moments.MugerTuset
import Papers.arxiv_2011_06344.ContourCounterexample

/-!
# Unit-Interval Polynomial Moments and Counterexample to the Critical-Value Conjecture

Formalization of the unit-interval moment framework, the Müger–Tuset strict positivity theorem, the
real-quadratic counterexample $f(x) = 4 - (x + 1)^2$ refuting the Müger–Tuset critical-value
conjecture, the real-coefficient supremum identity, and the affine interval invariance of the
complex supremum-norm moment conjecture from Greg Markowsky and Dylan Phung, *Remarks on results by
Müger and Tuset on the moments of polynomials*, `arXiv:2011.06344v1` (lines 78–107).

For a complex-valued function $f$ on $[0, 1]$, the $p$-th moment is $M_p = \int_0^1 f(x)^p \, dx$
and the asymptotic root-moment growth is $L(f) = \limsup_{p \to \infty} |M_p|^{1/p}$. When $f$ is a
nonzero complex polynomial, Müger and Tuset proved that $L(f) > 0$ and introduced the finite set
$\mathcal{S} = \{f(z) : z \in \mathbb{C},\, f'(z) = 0\} \cup \{f(0), f(1)\}$, conjecturing that
$L(f) = \max\{|s| : s \in \mathcal{S}\}$. Markowsky and Phung refute this conjecture via the real
quadratic $f(x) = 4 - (x + 1)^2$, whose modulus on $[0, 1]$ is bounded by $3$ (with $L(f) = 3$ by
the real-coefficient identity), whereas $f'(-1) = 0$ and $f(-1) = 4$ yield
$\max\{|s| : s \in \mathcal{S}\} = 4$. Passing to arbitrary nondegenerate intervals $[a, b]$ by
invertible affine-linear maps preserves the validity of the supremum-norm conjecture
$L(f) = \sup_{x \in [a, b]} |f(x)|$, which is therefore false on every nondegenerate compact
interval $[a, b]$.

## Main declarations

- **Unit-interval moments, growth rate $L(f)$, and critical-and-endpoint set $\mathcal{S}$**:
  `Papers.arxiv_2011_06344.unitPowerMoment`, `Papers.arxiv_2011_06344.unitPowerMoment_eq_integral`,
  `Papers.arxiv_2011_06344.unitMoment`, `Papers.arxiv_2011_06344.unitMoment_eq_integral`,
  `Papers.arxiv_2011_06344.unitMomentGrowth`, `Papers.arxiv_2011_06344.unitMomentGrowth_eq_limsup`,
  `Papers.arxiv_2011_06344.unitMomentGrowth_eq_limsup_pnat`,
  `Papers.arxiv_2011_06344.unitCriticalEndpointValues`,
  `Papers.arxiv_2011_06344.mem_unitCriticalEndpointValues`,
  `Papers.arxiv_2011_06344.isGreatest_sSup_norm_unitCriticalEndpointValues`.
- **Müger–Tuset strict positivity on $[0, 1]$**:
  `Papers.arxiv_2011_06344.unitMomentGrowth_pos`.
- **Müger–Tuset critical-value conjecture and quadratic counterexample $f(x) = 4 - (x + 1)^2$**:
  `Papers.arxiv_2011_06344.MugerTusetCriticalValueConjecture`,
  `Papers.arxiv_2011_06344.markowskyPhungRealPoly`,
  `Papers.arxiv_2011_06344.norm_eval_markowskyPhungRealPoly_le_three`,
  `Papers.arxiv_2011_06344.intervalSupNorm_markowskyPhungRealPoly`,
  `Papers.arxiv_2011_06344.unitMomentGrowth_markowskyPhungRealPoly`,
  `Papers.arxiv_2011_06344.unitMomentGrowth_markowskyPhungRealPoly_le`,
  `Papers.arxiv_2011_06344.unitCriticalEndpointValues_markowskyPhungRealPoly`,
  `Papers.arxiv_2011_06344.sSup_norm_unitCriticalEndpointValues_markowskyPhungRealPoly`,
  `Papers.arxiv_2011_06344.markowskyPhungRealPoly_unitMomentGrowth_and_criticalMax`,
  `Papers.arxiv_2011_06344.not_mugerTusetCriticalValueConjecture`.
- **Real-coefficient identity and affine equivalence across compact intervals**:
  `Papers.arxiv_2011_06344.unitMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero`,
  `Papers.arxiv_2011_06344.exists_coeff_im_ne_zero_of_unitMomentGrowth_ne_intervalSupNorm`,
  `Papers.arxiv_2011_06344.SupNormMomentConjectureOn`,
  `Papers.arxiv_2011_06344.supNormMomentConjectureOn_iff_of_lt`,
  `Papers.arxiv_2011_06344.supNormMomentConjectureOn_zero_one_iff_neg_one_one`,
  `Papers.arxiv_2011_06344.not_supNormMomentConjectureOn`.

## Source correspondence

- `main.tex` (`arXiv:2011.06344v1`, lines 78–107):
  - Line 78 (unit-interval $p$-th moment $M_p = \int_0^1 f(x)^p \, dx$ for $p \in \mathbb{N}_+$):
    `Papers.arxiv_2011_06344.unitPowerMoment`,
    `Papers.arxiv_2011_06344.unitPowerMoment_eq_integral`,
    `Papers.arxiv_2011_06344.unitMoment`, `Papers.arxiv_2011_06344.unitMoment_eq_integral`,
    `Papers.arxiv_2011_06344.unitMomentGrowth_eq_limsup_pnat`.
  - Lines 80–82 (Theorem 1: $L(f) := \limsup_{p \to \infty} |M_p|^{1/p} > 0$ for
    nonzero $f \in \mathbb{C}[X]$):
    `Papers.arxiv_2011_06344.unitMomentGrowth`,
    `Papers.arxiv_2011_06344.unitMomentGrowth_eq_limsup`,
    `Papers.arxiv_2011_06344.unitMomentGrowth_pos`.
  - Lines 84–96 (critical-and-endpoint value set $\mathcal{S}$ and Müger–Tuset conjecture
    $\limsup_{p \to \infty} |M_p|^{1/p} = \max\{|s| : s \in \mathcal{S}\}$):
    `Papers.arxiv_2011_06344.unitCriticalEndpointValues`,
    `Papers.arxiv_2011_06344.mem_unitCriticalEndpointValues`,
    `Papers.arxiv_2011_06344.unitCriticalEndpointValues_eq_setOf_union`,
    `Papers.arxiv_2011_06344.isGreatest_sSup_norm_unitCriticalEndpointValues`,
    `Papers.arxiv_2011_06344.MugerTusetCriticalValueConjecture`,
    `Papers.arxiv_2011_06344.not_mugerTusetCriticalValueConjecture`.
  - Lines 98–103 (Proposition 2 and proof for $f(x) = 4 - (x + 1)^2$: $|f(x)| \le 3$ on $[0, 1]$,
    $\sup_{x \in [0, 1]} |f(x)| = 3$, $L(f) = 3 \le 3$, $f'(-1) = 0$, $f(-1) = 4$, and
    $\max\{|s| : s \in \mathcal{S}\} = 4$):
    `Papers.arxiv_2011_06344.markowskyPhungRealPoly`,
    `Papers.arxiv_2011_06344.coeff_im_markowskyPhungRealPoly`,
    `Papers.arxiv_2011_06344.norm_eval_markowskyPhungRealPoly_le_three`,
    `Papers.arxiv_2011_06344.intervalSupNorm_markowskyPhungRealPoly`,
    `Papers.arxiv_2011_06344.unitMomentGrowth_markowskyPhungRealPoly_le`,
    `Papers.arxiv_2011_06344.unitMomentGrowth_markowskyPhungRealPoly`,
    `Papers.arxiv_2011_06344.eval_derivative_markowskyPhungRealPoly_neg_one`,
    `Papers.arxiv_2011_06344.eval_markowskyPhungRealPoly_neg_one`,
    `Papers.arxiv_2011_06344.unitCriticalEndpointValues_markowskyPhungRealPoly`,
    `Papers.arxiv_2011_06344.sSup_norm_unitCriticalEndpointValues_markowskyPhungRealPoly`,
    `Papers.arxiv_2011_06344.markowskyPhungRealPoly_unitMomentGrowth_and_criticalMax`.
  - Line 106 (real-coefficient identity $L(f) = \sup_{x \in [0, 1]} |f(x)|$, necessity of a
    non-real coefficient for any counterexample, and affine equivalence of the supremum-norm
    conjecture between $[0, 1]$, $[-1, 1]$, and arbitrary intervals $[a, b]$):
    `Papers.arxiv_2011_06344.unitMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero`,
    `Papers.arxiv_2011_06344.exists_coeff_im_ne_zero_of_unitMomentGrowth_ne_intervalSupNorm`,
    `Papers.arxiv_2011_06344.SupNormMomentConjectureOn`,
    `Papers.arxiv_2011_06344.supNormMomentConjectureOn_iff_of_lt`,
    `Papers.arxiv_2011_06344.supNormMomentConjectureOn_zero_one_iff_neg_one_one`,
    `Papers.arxiv_2011_06344.not_supNormMomentConjectureOn`.

-/

public section
noncomputable section

namespace Papers.arxiv_2011_06344

open Polynomial PaperLib.Polynomial
open scoped Polynomial

/-! ### 1. Unit-Interval Moments, Asymptotic Growth $L(f)$, and Critical-Endpoint Set -/


/-- The $p$-th unit-interval power moment $M_p = \int_0^1 f(x)^p \, dx$ of a complex-valued
function `f : ℝ → ℂ` on $[0, 1]$. -/
@[expose] def unitPowerMoment (f : ℝ → ℂ) (p : ℕ) : ℂ :=
  PaperLib.MeasureTheory.intervalPowerMoment f 0 1 p

theorem unitPowerMoment_def (f : ℝ → ℂ) (p : ℕ) :
    unitPowerMoment f p = PaperLib.MeasureTheory.intervalPowerMoment f 0 1 p := rfl

/-- Integral representation $M_p = \int_0^1 f(x)^p \, dx$ of `unitPowerMoment`. -/
theorem unitPowerMoment_eq_integral (f : ℝ → ℂ) (p : ℕ) :
    unitPowerMoment f p = ∫ x in (0 : ℝ)..1, f x ^ p :=
  PaperLib.MeasureTheory.intervalPowerMoment_def f 0 1 p

@[simp, grind =] theorem unitPowerMoment_zero_exp (f : ℝ → ℂ) :
    unitPowerMoment f 0 = 1 := by
  simp [unitPowerMoment_def]

@[simp, grind =] theorem unitPowerMoment_zero_fun {p : ℕ} (hp : p ≠ 0) :
    unitPowerMoment 0 p = 0 := by
  rw [unitPowerMoment_def, PaperLib.MeasureTheory.intervalPowerMoment_zero_fun 0 1 hp]

/-- The $p$-th unit-interval power moment of a constant function `c` equals $c^p$. -/
theorem unitPowerMoment_const (c : ℂ) (p : ℕ) :
    unitPowerMoment (fun _ ↦ c) p = c ^ p := by
  rw [unitPowerMoment_def, PaperLib.MeasureTheory.intervalPowerMoment_const]
  simp

/-- Pointwise multiplication by `c : ℂ` scales `unitPowerMoment` by $c^p$. -/
theorem unitPowerMoment_smul (c : ℂ) (f : ℝ → ℂ) (p : ℕ) :
    unitPowerMoment (fun x ↦ c * f x) p = c ^ p * unitPowerMoment f p :=
  PaperLib.MeasureTheory.intervalPowerMoment_smul c f 0 1 p



/-- The $p$-th unit-interval moment $M_p(f) = \int_0^1 f(x)^p \, dx$ of a complex polynomial
`f : ℂ[X]` on $[0, 1]$. -/
@[expose] def unitMoment (f : ℂ[X]) (p : ℕ) : ℂ :=
  intervalMoment f 0 1 p

theorem unitMoment_def (f : ℂ[X]) (p : ℕ) :
    unitMoment f p = intervalMoment f 0 1 p := rfl

/-- Integral representation $M_p(f) = \int_0^1 f(x)^p \, dx$ of
`Papers.arxiv_2011_06344.unitMoment`. -/
theorem unitMoment_eq_integral (f : ℂ[X]) (p : ℕ) :
    unitMoment f p = ∫ x in (0 : ℝ)..1, f.eval (x : ℂ) ^ p :=
  intervalMoment_eq_integral f 0 1 p

/-- `Papers.arxiv_2011_06344.unitMoment` agrees with `unitPowerMoment` of $x \mapsto f(x)$. -/
theorem unitMoment_eq_unitPowerMoment (f : ℂ[X]) (p : ℕ) :
    unitMoment f p = unitPowerMoment (fun x : ℝ ↦ f.eval (x : ℂ)) p := by
  rw [unitMoment_eq_integral, unitPowerMoment_eq_integral]

@[simp, grind =] theorem unitMoment_zero_exp (f : ℂ[X]) :
    unitMoment f 0 = 1 := by
  simp [unitMoment_def]

@[simp, grind =] theorem unitMoment_zero {p : ℕ} (hp : p ≠ 0) :
    unitMoment (0 : ℂ[X]) p = 0 := by
  rw [unitMoment_def, intervalMoment_zero 0 1 hp]

/-- The $p$-th unit-interval moment of a constant polynomial `C c` equals $c^p$. -/
theorem unitMoment_C (c : ℂ) (p : ℕ) :
    unitMoment (C c) p = c ^ p := by
  rw [unitMoment_def, intervalMoment_C]
  simp

/-- Scalar multiplication by `c : ℂ` scales `Papers.arxiv_2011_06344.unitMoment` by $c^p$. -/
theorem unitMoment_smul (c : ℂ) (f : ℂ[X]) (p : ℕ) :
    unitMoment (c • f) p = c ^ p * unitMoment f p :=
  intervalMoment_smul c f 0 1 p

/-- The unit-interval asymptotic root-moment growth $L(f) = \limsup_{p \to \infty} |M_p(f)|^{1/p}$
of a complex polynomial `f : ℂ[X]` on $[0, 1]$. -/
@[expose] def unitMomentGrowth (f : ℂ[X]) : ℝ :=
  asympMomentGrowth f 0 1

theorem unitMomentGrowth_def (f : ℂ[X]) :
    unitMomentGrowth f = asympMomentGrowth f 0 1 := rfl

/-- `Filter.limsup` representation of `Papers.arxiv_2011_06344.unitMomentGrowth` over `p : ℕ`. -/
theorem unitMomentGrowth_eq_limsup (f : ℂ[X]) :
    unitMomentGrowth f =
      Filter.limsup (fun p : ℕ ↦ ‖(unitMoment f) p‖ ^ ((1 : ℝ) / (p : ℝ))) Filter.atTop := by
  rw [unitMomentGrowth_def, asympMomentGrowth_def, PaperLib.MeasureTheory.asympMomentGrowth_def]
  simp_rw [unitMoment_def, intervalMoment_def]

/-- Positive-integer (`ℕ+`) `Filter.limsup` representation of
`Papers.arxiv_2011_06344.unitMomentGrowth`
matching $L(f) = \limsup_{p \to \infty} |M_p|^{1/p}$ over $p \in \mathbb{N}_+$. -/
theorem unitMomentGrowth_eq_limsup_pnat (f : ℂ[X]) :
    unitMomentGrowth f =
      Filter.limsup
        (fun p : ℕ+ ↦ ‖(unitMoment f) (p : ℕ)‖ ^ ((1 : ℝ) / ((p : ℕ) : ℝ))) Filter.atTop := by
  rw [unitMomentGrowth_def, asympMomentGrowth_eq_limsup_pnat]
  simp_rw [unitMoment_def]

/-- Shifted-index `Filter.limsup` representation of `Papers.arxiv_2011_06344.unitMomentGrowth`
over `p + 1`. -/
theorem unitMomentGrowth_eq_limsup_add_one (f : ℂ[X]) :
    unitMomentGrowth f =
      Filter.limsup
        (fun p : ℕ ↦ ‖(unitMoment f) (p + 1)‖ ^ ((1 : ℝ) / ((p + 1 : ℕ) : ℝ))) Filter.atTop := by
  rw [unitMomentGrowth_def, asympMomentGrowth_eq_limsup_add_one]
  simp_rw [unitMoment_def]

/-- Lower coboundedness guard (`Filter.IsCoboundedUnder (· ≤ ·)`) for the root-moment sequence of
`f` on $[0, 1]$. -/
theorem isCoboundedUnder_le_root_unitMoment (f : ℂ[X]) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖(unitMoment f) p‖ ^ ((1 : ℝ) / (p : ℝ))) := by
  simp_rw [unitMoment_def]
  exact isCoboundedUnder_le_root_intervalMoment f 0 1

/-- Upper boundedness guard (`Filter.IsBoundedUnder (· ≤ ·)`) for the root-moment sequence of `f`
on $[0, 1]$. -/
theorem isBoundedUnder_le_root_unitMoment (f : ℂ[X]) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖(unitMoment f) p‖ ^ ((1 : ℝ) / (p : ℝ))) := by
  simp_rw [unitMoment_def]
  exact isBoundedUnder_le_root_intervalMoment f 0 1

/-- The unit-interval asymptotic root-moment growth `(unitMomentGrowth f)` is nonnegative. -/
theorem unitMomentGrowth_nonneg (f : ℂ[X]) : 0 ≤ unitMomentGrowth f :=
  asympMomentGrowth_nonneg f 0 1

@[simp, grind =] theorem unitMomentGrowth_zero : unitMomentGrowth (0 : ℂ[X]) = 0 :=
  asympMomentGrowth_zero 0 1

/-- The unit-interval asymptotic root-moment growth of a constant polynomial `C c` equals `‖c‖`. -/
theorem unitMomentGrowth_C (c : ℂ) : unitMomentGrowth (C c) = ‖c‖ :=
  asympMomentGrowth_C zero_lt_one c

/-- Scalar multiplication by `c : ℂ` scales `Papers.arxiv_2011_06344.unitMomentGrowth` by `‖c‖`. -/
theorem unitMomentGrowth_smul (c : ℂ) (f : ℂ[X]) :
    unitMomentGrowth (c • f) = ‖c‖ * unitMomentGrowth f :=
  asympMomentGrowth_smul c f 0 1

/-- General supremum upper bound $L(f) \le \sup_{x \in [0, 1]} |f(x)|$ on $[0, 1]$. -/
theorem unitMomentGrowth_le_intervalSupNorm (f : ℂ[X]) :
    unitMomentGrowth f ≤ intervalSupNorm f 0 1 :=
  asympMomentGrowth_le_intervalSupNorm f zero_le_one

/-- The critical-and-endpoint value set
$\mathcal{S}(f) = \{f(z) : z \in \mathbb{C},\, f'(z) = 0\} \cup \{f(0), f(1)\}$ of a complex
polynomial `f : ℂ[X]` on $[0, 1]$. -/
@[expose] def unitCriticalEndpointValues (f : ℂ[X]) : Set ℂ :=
  criticalEndpointValues f 0 1

theorem unitCriticalEndpointValues_def (f : ℂ[X]) :
    unitCriticalEndpointValues f = criticalEndpointValues f 0 1 := rfl

/-- Membership characterization for `Papers.arxiv_2011_06344.unitCriticalEndpointValues`: `s` lies
in
$\mathcal{S}(f)$ if and only if $s = f(z)$ for some critical point $z \in \mathbb{C}$ with
$f'(z) = 0$, or $s = f(0)$, or $s = f(1)$. -/
@[simp, grind =] theorem mem_unitCriticalEndpointValues {f : ℂ[X]} {s : ℂ} :
    s ∈ unitCriticalEndpointValues f ↔
      (∃ z : ℂ, f.derivative.eval z = 0 ∧ f.eval z = s) ∨ s = f.eval 0 ∨ s = f.eval 1 := by
  rw [unitCriticalEndpointValues_def, mem_criticalEndpointValues, Complex.ofReal_zero,
    Complex.ofReal_one]

/-- Set-union decomposition
$\mathcal{S}(f) = \{f(z) : z \in \mathbb{C},\, f'(z) = 0\} \cup \{f(0), f(1)\}$. -/
theorem unitCriticalEndpointValues_eq_setOf_union (f : ℂ[X]) :
    unitCriticalEndpointValues f =
      {s : ℂ | ∃ z : ℂ, f.derivative.eval z = 0 ∧ f.eval z = s} ∪ {f.eval 0, f.eval 1} := by
  ext s
  simp only [mem_unitCriticalEndpointValues, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Decomposition of `(unitCriticalEndpointValues f)` as `f.criticalValues ℂ ∪ {f.eval 0, f.eval
1}`.
-/
theorem unitCriticalEndpointValues_eq_criticalValues_union (f : ℂ[X]) :
    unitCriticalEndpointValues f = f.criticalValues ℂ ∪ {f.eval 0, f.eval 1} := by
  rw [unitCriticalEndpointValues_def, criticalEndpointValues_eq_union, Complex.ofReal_zero,
    Complex.ofReal_one]

/-- The left endpoint value $f(0)$ belongs to `(unitCriticalEndpointValues f)`. -/
theorem eval_zero_mem_unitCriticalEndpointValues (f : ℂ[X]) :
    f.eval 0 ∈ unitCriticalEndpointValues f :=
  mem_unitCriticalEndpointValues.mpr (Or.inr (Or.inl rfl))

/-- The right endpoint value $f(1)$ belongs to `(unitCriticalEndpointValues f)`. -/
theorem eval_one_mem_unitCriticalEndpointValues (f : ℂ[X]) :
    f.eval 1 ∈ unitCriticalEndpointValues f :=
  mem_unitCriticalEndpointValues.mpr (Or.inr (Or.inr rfl))

/-- Every critical value $f(z)$ at a complex root $z$ of $f'$ belongs to
`(unitCriticalEndpointValues f)`. -/
theorem eval_mem_unitCriticalEndpointValues_of_derivative_eval_eq_zero {f : ℂ[X]} {z : ℂ}
    (hz : f.derivative.eval z = 0) :
    f.eval z ∈ unitCriticalEndpointValues f :=
  mem_unitCriticalEndpointValues.mpr (Or.inl ⟨z, hz, rfl⟩)

/-- For every complex polynomial `f : ℂ[X]`, the set `(unitCriticalEndpointValues f)` is finite. -/
theorem unitCriticalEndpointValues_finite (f : ℂ[X]) :
    (unitCriticalEndpointValues f).Finite :=
  criticalEndpointValues_finite f 0 1

/-- For every complex polynomial `f : ℂ[X]`, the set `(unitCriticalEndpointValues f)` is nonempty.
-/
theorem unitCriticalEndpointValues_nonempty (f : ℂ[X]) :
    (unitCriticalEndpointValues f).Nonempty :=
  criticalEndpointValues_nonempty f 0 1

/-- Attainment of $\max\{|s| : s \in \mathcal{S}(f)\}$: the supremum
`sSup (norm '' unitCriticalEndpointValues f)` is the greatest element of
`{|s| : s ∈ unitCriticalEndpointValues f}`. -/
theorem isGreatest_sSup_norm_unitCriticalEndpointValues (f : ℂ[X]) :
    IsGreatest (norm '' unitCriticalEndpointValues f)
      (sSup (norm '' unitCriticalEndpointValues f)) :=
  isGreatest_sSup_norm_criticalEndpointValues f 0 1

/-- Every $s \in \mathcal{S}(f)$ satisfies $|s| \le \max_{w \in \mathcal{S}(f)} |w|$. -/
theorem norm_mem_le_sSup_unitCriticalEndpointValues {f : ℂ[X]} {s : ℂ}
    (hs : s ∈ unitCriticalEndpointValues f) :
    ‖s‖ ≤ sSup (norm '' unitCriticalEndpointValues f) :=
  norm_mem_le_sSup_criticalEndpointValues hs

/-! ### 2. Müger–Tuset Strict Positivity on the Unit Interval -/

/-- **Müger–Tuset strict positivity on $[0, 1]$**: for every nonzero complex polynomial `f : ℂ[X]`,
the asymptotic root-moment growth $L(f) = \limsup_{p \to \infty} |M_p(f)|^{1/p}$ is strictly
positive. -/
theorem unitMomentGrowth_pos {f : ℂ[X]} (hf : f ≠ 0) : 0 < unitMomentGrowth f :=
  asympMomentGrowth_unit_pos hf

/-! ### 3. Refutation of the Müger–Tuset Critical-Value Conjecture -/

/-- The **Müger–Tuset critical-value conjecture**: for every nonzero complex polynomial
$f \in \mathbb{C}[X]$, the unit-interval asymptotic root-moment growth $L(f)$ equals
$\max\{|s| : s \in \mathcal{S}(f)\}$. -/
@[expose] def MugerTusetCriticalValueConjecture : Prop :=
  ∀ f : ℂ[X], f ≠ 0 → unitMomentGrowth f = sSup (norm '' unitCriticalEndpointValues f)

theorem mugerTusetCriticalValueConjecture_def :
    MugerTusetCriticalValueConjecture =
      (∀ f : ℂ[X], f ≠ 0 → unitMomentGrowth f = sSup (norm '' unitCriticalEndpointValues f)) := rfl

@[simp, grind =] theorem mugerTusetCriticalValueConjecture_iff :
    MugerTusetCriticalValueConjecture ↔
      ∀ f : ℂ[X], f ≠ 0 → unitMomentGrowth f = sSup (norm '' unitCriticalEndpointValues f) :=
  Iff.rfl

/-- For every complex polynomial `f` of degree at most $1$, the critical-and-endpoint maximum
formula $L(f) = \max\{|s| : s \in \mathcal{S}(f)\}$ holds on $[0, 1]$. -/
theorem unitMomentGrowth_eq_sSup_unitCriticalEndpointValues_of_natDegree_le_one {f : ℂ[X]}
    (hf : f.natDegree ≤ 1) :
    unitMomentGrowth f = sSup (norm '' unitCriticalEndpointValues f) :=
  asympMomentGrowth_eq_sSup_criticalEndpointValues_of_natDegree_le_one zero_lt_one hf

/-- The Markowsky–Phung real quadratic polynomial $f(X) = 4 - (X + 1)^2 \in \mathbb{C}[X]$
refuting `Papers.arxiv_2011_06344.MugerTusetCriticalValueConjecture`. -/
@[expose] def markowskyPhungRealPoly : ℂ[X] :=
  4 - (X + 1) ^ 2

theorem markowskyPhungRealPoly_def :
    markowskyPhungRealPoly = 4 - (X + 1) ^ 2 := rfl

@[simp, grind =] theorem eval_markowskyPhungRealPoly (z : ℂ) :
    markowskyPhungRealPoly.eval z = 4 - (z + 1) ^ 2 := by
  simp [markowskyPhungRealPoly_def]

/-- `markowskyPhungRealPoly` is the complexification of $4 - (X + 1)^2 \in \mathbb{R}[X]$. -/
theorem markowskyPhungRealPoly_eq_map_ofReal :
    markowskyPhungRealPoly = ((4 - (X + 1) ^ 2 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
  simp [markowskyPhungRealPoly_def]

/-- Expanded monomial form $f(X) = -X^2 - 2X + 3$ of `markowskyPhungRealPoly`. -/
theorem markowskyPhungRealPoly_eq_expanded :
    markowskyPhungRealPoly = -X ^ 2 - 2 * X + 3 := by
  rw [markowskyPhungRealPoly_def]
  ring

/-- The formal derivative of $f(X) = 4 - (X + 1)^2$ is $-2(X + 1)$. -/
theorem derivative_markowskyPhungRealPoly :
    markowskyPhungRealPoly.derivative = -2 * (X + 1) := by
  rw [markowskyPhungRealPoly_eq_expanded]
  apply Polynomial.funext
  intro z
  simp only [derivative_add, derivative_sub, derivative_neg, derivative_pow, derivative_X,
    derivative_mul, derivative_ofNat, zero_mul, zero_add, add_zero, mul_one, eval_sub, eval_neg,
    eval_mul, eval_C, eval_ofNat, eval_pow, eval_X, eval_add, eval_one]
  ring

@[simp, grind =] theorem eval_derivative_markowskyPhungRealPoly (z : ℂ) :
    markowskyPhungRealPoly.derivative.eval z = -2 * (z + 1) := by
  rw [derivative_markowskyPhungRealPoly]
  simp

/-- `markowskyPhungRealPoly` has degree $2$. -/
theorem natDegree_markowskyPhungRealPoly :
    markowskyPhungRealPoly.natDegree = 2 := by
  have hrew : markowskyPhungRealPoly = -X ^ 2 - C 2 * X + C 3 := by
    rw [markowskyPhungRealPoly_eq_expanded, map_ofNat, map_ofNat]
  rw [hrew]
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h2 : n ≠ 2 := by omega
    have h1 : 1 ≠ n := by omega
    have h0 : n ≠ 0 := by omega
    simp [coeff_X_pow, coeff_X, coeff_C, h2, h1, h0]
  · simp [coeff_X_pow]

/-- `markowskyPhungRealPoly` is nonzero. -/
theorem markowskyPhungRealPoly_ne_zero : markowskyPhungRealPoly ≠ 0 := by
  intro h
  have hdeg := natDegree_markowskyPhungRealPoly
  rw [h, natDegree_zero] at hdeg
  omega

/-- Every coefficient of `markowskyPhungRealPoly` has zero imaginary part. -/
theorem coeff_im_markowskyPhungRealPoly (n : ℕ) :
    (markowskyPhungRealPoly.coeff n).im = 0 := by
  rw [markowskyPhungRealPoly_eq_map_ofReal, coeff_map, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, mul_one, Complex.ofReal_im]

/-- At the left endpoint $x = 0$, $f(0) = 3$. -/
theorem eval_markowskyPhungRealPoly_zero : markowskyPhungRealPoly.eval 0 = 3 := by
  rw [eval_markowskyPhungRealPoly]
  norm_num

/-- At the right endpoint $x = 1$, $f(1) = 0$. -/
theorem eval_markowskyPhungRealPoly_one : markowskyPhungRealPoly.eval 1 = 0 := by
  rw [eval_markowskyPhungRealPoly]
  norm_num

/-- At $z = -1$, $f'(-1) = 0$. -/
theorem eval_derivative_markowskyPhungRealPoly_neg_one :
    markowskyPhungRealPoly.derivative.eval (-1) = 0 := by
  rw [eval_derivative_markowskyPhungRealPoly]
  norm_num

/-- At the critical point $z = -1$, $f(-1) = 4$. -/
theorem eval_markowskyPhungRealPoly_neg_one : markowskyPhungRealPoly.eval (-1) = 4 := by
  rw [eval_markowskyPhungRealPoly]
  norm_num

/-- On $[0, 1]$, $f(x) = 4 - (x + 1)^2$ satisfies $|f(x)| \le 3$. -/
theorem norm_eval_markowskyPhungRealPoly_le_three {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ‖markowskyPhungRealPoly.eval (x : ℂ)‖ ≤ 3 := by
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  have hreal : markowskyPhungRealPoly.eval (x : ℂ) = ((4 - (x + 1) ^ 2 : ℝ) : ℂ) := by
    rw [eval_markowskyPhungRealPoly]
    push_cast
    ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- The uniform supremum $\sup_{x \in [0, 1]} |f(x)|$ of $f(x) = 4 - (x + 1)^2$ on $[0, 1]$ equals
$3$. -/
theorem intervalSupNorm_markowskyPhungRealPoly :
    intervalSupNorm markowskyPhungRealPoly 0 1 = 3 := by
  refine le_antisymm ?_ ?_
  · rw [intervalSupNorm_le_iff _ zero_le_one]
    exact fun _ hx ↦ norm_eval_markowskyPhungRealPoly_le_three hx
  · have h0 : ‖markowskyPhungRealPoly.eval ((0 : ℝ) : ℂ)‖ = 3 := by
      rw [Complex.ofReal_zero, eval_markowskyPhungRealPoly_zero]
      norm_num
    rw [← h0]
    exact norm_eval_le_intervalSupNorm markowskyPhungRealPoly (Set.left_mem_Icc.mpr zero_le_one)

/-- Upper bound $L(f) \le 3$ on the unit-interval asymptotic root-moment growth of
$f(x) = 4 - (x + 1)^2$. -/
theorem unitMomentGrowth_markowskyPhungRealPoly_le :
    unitMomentGrowth markowskyPhungRealPoly ≤ 3 :=
  (unitMomentGrowth_le_intervalSupNorm markowskyPhungRealPoly).trans_eq
    intervalSupNorm_markowskyPhungRealPoly

/-- Exact unit-interval asymptotic root-moment growth $L(f) = 3$ for $f(x) = 4 - (x + 1)^2$. -/
theorem unitMomentGrowth_markowskyPhungRealPoly :
    unitMomentGrowth markowskyPhungRealPoly = 3 := by
  rw [unitMomentGrowth_def,
    asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero zero_lt_one
      coeff_im_markowskyPhungRealPoly,
    intervalSupNorm_markowskyPhungRealPoly]

/-- For $f(x) = 4 - (x + 1)^2$, the critical-and-endpoint value set $\mathcal{S}(f)$ on $[0, 1]$ is
$\{4, 3, 0\}$. -/
theorem unitCriticalEndpointValues_markowskyPhungRealPoly :
    unitCriticalEndpointValues markowskyPhungRealPoly = {4, 3, 0} := by
  ext s
  rw [mem_unitCriticalEndpointValues, eval_markowskyPhungRealPoly_zero,
    eval_markowskyPhungRealPoly_one]
  simp only [eval_derivative_markowskyPhungRealPoly, eval_markowskyPhungRealPoly,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨z, hz, rfl⟩ | rfl | rfl)
    · have hz1 : z + 1 = 0 := by
        rcases mul_eq_zero.mp hz with h2 | h1
        · norm_num at h2
        · exact h1
      left
      rw [hz1]
      norm_num
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨-1, by norm_num, by norm_num⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- For $f(x) = 4 - (x + 1)^2$, the maximum critical-or-endpoint modulus
$\max\{|s| : s \in \mathcal{S}(f)\}$ equals $4$. -/
theorem sSup_norm_unitCriticalEndpointValues_markowskyPhungRealPoly :
    sSup (norm '' unitCriticalEndpointValues markowskyPhungRealPoly) = 4 := by
  have himg : norm '' unitCriticalEndpointValues markowskyPhungRealPoly = ({4, 3, 0} : Set ℝ) := by
    rw [unitCriticalEndpointValues_markowskyPhungRealPoly]
    ext r
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl | rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨4, Or.inl rfl, by norm_num⟩
      · exact ⟨3, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨0, Or.inr (Or.inr rfl), by norm_num⟩
  rw [himg]
  have hfin : ({4, 3, 0} : Set ℝ).Finite :=
    ((Set.finite_singleton (0 : ℝ)).insert 3).insert 4
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨4, by simp⟩ ?_
    rintro r (rfl | rfl | rfl) <;> norm_num
  · exact le_csSup hfin.bddAbove (by simp)

/-- **Markowsky–Phung counterexample to the critical-value conjecture**: for
$f(x) = 4 - (x + 1)^2$, $L(f) \le 3$ whereas $\max\{|s| : s \in \mathcal{S}(f)\} = 4$. -/
theorem markowskyPhungRealPoly_unitMomentGrowth_and_criticalMax :
    unitMomentGrowth markowskyPhungRealPoly ≤ 3 ∧
      sSup (norm '' unitCriticalEndpointValues markowskyPhungRealPoly) = 4 :=
  ⟨unitMomentGrowth_markowskyPhungRealPoly_le,
    sSup_norm_unitCriticalEndpointValues_markowskyPhungRealPoly⟩

/-- Strict gap $L(f) < \max\{|s| : s \in \mathcal{S}(f)\}$ for $f(x) = 4 - (x + 1)^2$. -/
theorem unitMomentGrowth_lt_sSup_unitCriticalEndpointValues_markowskyPhungRealPoly :
    unitMomentGrowth markowskyPhungRealPoly <
      sSup (norm '' unitCriticalEndpointValues markowskyPhungRealPoly) := by
  have hle := unitMomentGrowth_markowskyPhungRealPoly_le
  rw [sSup_norm_unitCriticalEndpointValues_markowskyPhungRealPoly]
  linarith

/-- **Refutation of the Müger–Tuset critical-value conjecture**: it is false that every nonzero
complex polynomial $f \in \mathbb{C}[X]$ satisfies $L(f) = \max\{|s| : s \in \mathcal{S}(f)\}$. -/
theorem not_mugerTusetCriticalValueConjecture : ¬ MugerTusetCriticalValueConjecture := by
  intro h
  have heq := h markowskyPhungRealPoly markowskyPhungRealPoly_ne_zero
  have hle := unitMomentGrowth_markowskyPhungRealPoly_le
  rw [heq, sSup_norm_unitCriticalEndpointValues_markowskyPhungRealPoly] at hle
  linarith

/-- Unrestricted refutation: it is false that every $f \in \mathbb{C}[X]$ satisfies
$L(f) = \max\{|s| : s \in \mathcal{S}(f)\}$. -/
theorem not_forall_unitMomentGrowth_eq_sSup_unitCriticalEndpointValues :
    ¬ ∀ f : ℂ[X], unitMomentGrowth f = sSup (norm '' unitCriticalEndpointValues f) :=
  fun h ↦ not_mugerTusetCriticalValueConjecture fun f _ ↦ h f

/-! ### 4. Real-Coefficient Supremum Identity and Affine Equivalence Across Intervals -/

/-- **Real-coefficient unit-interval moment identity**: if every coefficient of `f : ℂ[X]` is real,
then $L(f) = \sup_{x \in [0, 1]} |f(x)|$. -/
theorem unitMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero {f : ℂ[X]}
    (hreal : ∀ n : ℕ, (f.coeff n).im = 0) :
    unitMomentGrowth f = intervalSupNorm f 0 1 :=
  asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero zero_lt_one hreal

/-- For any real polynomial `g : ℝ[X]`, its complexification `g.map (algebraMap ℝ ℂ)` satisfies
$L(g) = \sup_{x \in [0, 1]} |g(x)|$. -/
theorem unitMomentGrowth_map_ofReal (g : ℝ[X]) :
    unitMomentGrowth (g.map (algebraMap ℝ ℂ)) = intervalSupNorm (g.map (algebraMap ℝ ℂ)) 0 1 :=
  asympMomentGrowth_map_ofReal g zero_lt_one

/-- Any complex polynomial `f` on $[a, b]$ ($a < b$) whose asymptotic root-moment growth differs
from its uniform supremum norm must have at least one coefficient with nonzero imaginary part. -/
theorem exists_coeff_im_ne_zero_of_asympMomentGrowth_ne_intervalSupNorm {f : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hne : asympMomentGrowth f a b ≠ intervalSupNorm f a b) :
    ∃ n : ℕ, (f.coeff n).im ≠ 0 := by
  by_contra! hreal
  exact hne (asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero hab hreal)

/-- Any complex polynomial `f` on $[0, 1]$ with $L(f) \ne \sup_{x \in [0, 1]} |f(x)|$ must have at
least one non-real coefficient. -/
theorem exists_coeff_im_ne_zero_of_unitMomentGrowth_ne_intervalSupNorm {f : ℂ[X]}
    (hne : unitMomentGrowth f ≠ intervalSupNorm f 0 1) :
    ∃ n : ℕ, (f.coeff n).im ≠ 0 :=
  exists_coeff_im_ne_zero_of_asympMomentGrowth_ne_intervalSupNorm zero_lt_one hne

/-- The **interval supremum-norm moment conjecture** on $[a, b]$: every complex polynomial
$f \in \mathbb{C}[X]$ satisfies $\Gamma(f; a, b) = \sup_{x \in [a, b]} |f(x)|$. -/
@[expose] def SupNormMomentConjectureOn (a b : ℝ) : Prop :=
  ∀ f : ℂ[X], asympMomentGrowth f a b = intervalSupNorm f a b

theorem supNormMomentConjectureOn_def (a b : ℝ) :
    SupNormMomentConjectureOn a b =
      (∀ f : ℂ[X], asympMomentGrowth f a b = intervalSupNorm f a b) := rfl

@[simp, grind =] theorem supNormMomentConjectureOn_iff (a b : ℝ) :
    SupNormMomentConjectureOn a b ↔
      ∀ f : ℂ[X], asympMomentGrowth f a b = intervalSupNorm f a b := Iff.rfl

/-- Equivalence of `SupNormMomentConjectureOn 0 1` with $L(f) = \sup_{x \in [0, 1]} |f(x)|$ for all
$f \in \mathbb{C}[X]$. -/
theorem supNormMomentConjectureOn_zero_one_iff_unitMomentGrowth :
    SupNormMomentConjectureOn 0 1 ↔ ∀ f : ℂ[X], unitMomentGrowth f = intervalSupNorm f 0 1 :=
  Iff.rfl

/-- Restricting `SupNormMomentConjectureOn a b` to nonzero polynomials does not change its truth
value. -/
theorem supNormMomentConjectureOn_iff_forall_ne_zero (a b : ℝ) :
    SupNormMomentConjectureOn a b ↔
      ∀ f : ℂ[X], f ≠ 0 → asympMomentGrowth f a b = intervalSupNorm f a b := by
  refine ⟨fun h f _ ↦ h f, fun h f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact h f hf

/-- **Affine interval invariance of `SupNormMomentConjectureOn`**: for any two nondegenerate
compact intervals $[a, b]$ ($a < b$) and $[c, d]$ ($c < d$), `SupNormMomentConjectureOn a b` holds
if and only if `SupNormMomentConjectureOn c d` holds, via invertible affine reparametrizations. -/
theorem supNormMomentConjectureOn_iff_of_lt {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    SupNormMomentConjectureOn a b ↔ SupNormMomentConjectureOn c d := by
  constructor
  · intro hab_conj f
    rw [← asympMomentGrowth_comp_affineIntervalPoly f hcd hab,
      ← intervalSupNorm_comp_affineIntervalPoly f hcd hab]
    exact hab_conj (f.comp (affineIntervalPoly c d a b))
  · intro hcd_conj f
    rw [← asympMomentGrowth_comp_affineIntervalPoly f hab hcd,
      ← intervalSupNorm_comp_affineIntervalPoly f hab hcd]
    exact hcd_conj (f.comp (affineIntervalPoly a b c d))

/-- Equivalence of the complex supremum-norm moment conjecture between $[0, 1]$ and $[-1, 1]$. -/
theorem supNormMomentConjectureOn_zero_one_iff_neg_one_one :
    SupNormMomentConjectureOn 0 1 ↔ SupNormMomentConjectureOn (-1) 1 :=
  supNormMomentConjectureOn_iff_of_lt zero_lt_one (by norm_num)

/-- Refutation of `SupNormMomentConjectureOn (-1) 1` on $[-1, 1]$. -/
theorem not_supNormMomentConjectureOn_neg_one_one : ¬ SupNormMomentConjectureOn (-1) 1 :=
  fun h ↦ asympMomentGrowth_lt_intervalSupNorm_markowskyPhungComplexPoly.ne
    (h markowskyPhungComplexPoly)

/-- Refutation of `SupNormMomentConjectureOn 0 1` on $[0, 1]$. -/
theorem not_supNormMomentConjectureOn_zero_one : ¬ SupNormMomentConjectureOn 0 1 :=
  mt supNormMomentConjectureOn_zero_one_iff_neg_one_one.mp
    not_supNormMomentConjectureOn_neg_one_one

/-- **Refutation of `SupNormMomentConjectureOn` on every nondegenerate compact interval**: for all
$a < b$, there exists a complex polynomial $f \in \mathbb{C}[X]$ with
$\Gamma(f; a, b) \ne \sup_{x \in [a, b]} |f(x)|$. -/
theorem not_supNormMomentConjectureOn {a b : ℝ} (hab : a < b) :
    ¬ SupNormMomentConjectureOn a b :=
  mt (supNormMomentConjectureOn_iff_of_lt hab (by norm_num : (-1 : ℝ) < 1)).mp
    not_supNormMomentConjectureOn_neg_one_one

/-- On every nondegenerate compact interval $[a, b]$ ($a < b$), there exists a nonzero quadratic
complex polynomial $f \in \mathbb{C}[X]$ satisfying
$\Gamma(f; a, b) < \sup_{x \in [a, b]} |f(x)|$. -/
theorem exists_poly_asympMomentGrowth_lt_intervalSupNorm_of_lt {a b : ℝ} (hab : a < b) :
    ∃ f : ℂ[X], f ≠ 0 ∧ f.natDegree = 2 ∧ asympMomentGrowth f a b < intervalSupNorm f a b := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  refine ⟨markowskyPhungComplexPoly.comp (affineIntervalPoly (-1) 1 a b), ?_, ?_, ?_⟩
  · rw [comp_affineIntervalPoly_ne_zero_iff markowskyPhungComplexPoly h1 hab]
    exact markowskyPhungComplexPoly_ne_zero
  · rw [natDegree_comp_affineIntervalPoly markowskyPhungComplexPoly h1 hab]
    exact natDegree_markowskyPhungComplexPoly
  · rw [asympMomentGrowth_comp_affineIntervalPoly markowskyPhungComplexPoly h1 hab,
      intervalSupNorm_comp_affineIntervalPoly markowskyPhungComplexPoly h1 hab]
    exact asympMomentGrowth_lt_intervalSupNorm_markowskyPhungComplexPoly

end Papers.arxiv_2011_06344
