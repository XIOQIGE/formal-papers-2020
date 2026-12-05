module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh V. Pham, Thang V. Nguyen, Anh T.
   Pham, "A General Conditional BER Expression of Rectangular QAM in the Presence of Phase
   Noise", arXiv:2012.03422 (v1), https://arxiv.org/abs/2012.03422v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Extended Complementary Error Function and Gaussian Interval Probabilities

This module extends the real complementary error function `TauCeti.Real.erfc` to `EReal`
(`erfcEReal ⊥ = 2`, `erfcEReal ⊤ = 0`), defines the phase-rotated error-function kernel
$\Psi(\alpha, x, y, z, \varphi) = \mathrm{erfc}(\alpha(x + y \cos\varphi + z \sin\varphi))$,
and proves exact interval probability identities for zero-mean additive white Gaussian noise
$n \sim \mathcal{N}(0, N_0 / 2)$ across finite and semi-infinite decision intervals.

## Main declarations

- `erfcEReal`, `erfcEReal_bot`, `erfcEReal_top`, `erfcEReal_coe`: extension of
  `TauCeti.Real.erfc` to `EReal` matching $\mathrm{erfc}(-\infty) = 2$ and
  $\mathrm{erfc}(+\infty) = 0$.
- `erealShiftScale`: affine transformation $x \mapsto \alpha \cdot (x + c)$ on `EReal` for
  $\alpha > 0$ and $c \in \mathbb{R}$.
- `psi`: the QAM phase-noise error-function kernel
  $\Psi(\alpha, x, y, z, \varphi) = \mathrm{erfc}(\alpha(x + y \cos\varphi + z \sin\varphi))$
  for $\alpha > 0$, $x \in \mathrm{EReal}$, and $y, z, \varphi \in \mathbb{R}$.
- `gaussianReal_Ico_eq_erfc`, `gaussianReal_Iio_eq_erfc`, `gaussianReal_Ici_eq_erfc`,
  `gaussianReal_interval_eq_erfcEReal`: exact probability of a half-open interval
  $[l \cdot d, u \cdot d)$ under $a \cdot d + n$ with $n \sim \mathcal{N}(0, N_0/2)$ in terms of
  differences of `erfcEReal` values.

## Source correspondence

- `2020.08.14.thanh-working-first-draft-pham-DONE.tex`
  (`arXiv:2012.03422v1`, Section II.C Eq. (13) and Section III Eqs. (24)–(25)):
  - Eq. (13): `gaussianReal_interval_eq_erfcEReal`.
  - Section III (line 306) & Eqs. (24)–(25): `psi`, `psi_coe`, `psi_bot`, `psi_top`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2012_03422

/-- Complementary error function extended to `EReal`: `erfcEReal ⊥ = 2`,
`erfcEReal (x : ℝ) = TauCeti.Real.erfc x`, and `erfcEReal ⊤ = 0`. -/
noncomputable def erfcEReal : EReal → ℝ
  | ⊥ => 2
  | (x : ℝ) => TauCeti.Real.erfc x
  | ⊤ => 0

/-- Evaluation of `erfcEReal` at `-∞` (`⊥`). -/
@[simp, grind =]
theorem erfcEReal_bot : erfcEReal ⊥ = 2 := rfl

/-- Evaluation of `erfcEReal` at `+∞` (`⊤`). -/
@[simp, grind =]
theorem erfcEReal_top : erfcEReal ⊤ = 0 := rfl

/-- Evaluation of `erfcEReal` at a finite real `x : ℝ`. -/
@[simp, grind =]
theorem erfcEReal_coe (x : ℝ) : erfcEReal (x : EReal) = TauCeti.Real.erfc x := rfl

/-- Affine map $x \mapsto \alpha \cdot (x + c)$ on `EReal` for $\alpha > 0$ and $c \in \mathbb{R}$,
fixing `⊥` and `⊤`. -/
noncomputable def erealShiftScale (α : ℝ) (x : EReal) (c : ℝ) : EReal :=
  match x with
  | ⊥ => ⊥
  | (r : ℝ) => ((α * (r + c) : ℝ) : EReal)
  | ⊤ => ⊤

/-- `erealShiftScale` fixes `⊥`. -/
@[simp, grind =]
theorem erealShiftScale_bot (α c : ℝ) : erealShiftScale α ⊥ c = ⊥ := rfl

/-- `erealShiftScale` fixes `⊤`. -/
@[simp, grind =]
theorem erealShiftScale_top (α c : ℝ) : erealShiftScale α ⊤ c = ⊤ := rfl

/-- `erealShiftScale` on a finite real `(r : EReal)`. -/
@[simp, grind =]
theorem erealShiftScale_coe (α r c : ℝ) :
    erealShiftScale α (r : EReal) c = ((α * (r + c) : ℝ) : EReal) := rfl

/-- The phase-rotated complementary error function kernel
$\Psi(\alpha, x, y, z, \varphi) = \mathrm{erfc}(\alpha (x + y \cos\varphi + z \sin\varphi))$,
extended continuously to $x \in \{\bot, \top\}$ via `erfcEReal`. -/
noncomputable def psi (α : ℝ) (x : EReal) (y z φ : ℝ) : ℝ :=
  erfcEReal (erealShiftScale α x (y * Real.cos φ + z * Real.sin φ))

/-- Defining formula for `psi`. -/
theorem psi_def (α : ℝ) (x : EReal) (y z φ : ℝ) :
    psi α x y z φ = erfcEReal (erealShiftScale α x (y * Real.cos φ + z * Real.sin φ)) := rfl

/-- Evaluation of `psi` at a finite real `x : ℝ`. -/
@[simp, grind =]
theorem psi_coe (α x y z φ : ℝ) :
    psi α (x : EReal) y z φ =
      TauCeti.Real.erfc (α * (x + y * Real.cos φ + z * Real.sin φ)) := by
  simp only [psi_def, erealShiftScale_coe, erfcEReal_coe]
  ring_nf

/-- Evaluation of `psi` at `x = ⊥` (`-∞`). -/
@[simp, grind =]
theorem psi_bot (α y z φ : ℝ) : psi α ⊥ y z φ = 2 := rfl

/-- Evaluation of `psi` at `x = ⊤` (`+∞`). -/
@[simp, grind =]
theorem psi_top (α y z φ : ℝ) : psi α ⊤ y z φ = 0 := rfl

/-- At zero phase noise (`φ = 0`), `psi α x y z 0` reduces to `erfcEReal (erealShiftScale α x y)`.
-/
@[simp, grind =]
theorem psi_zero_phase (α : ℝ) (x : EReal) (y z : ℝ) :
    psi α x y z 0 = erfcEReal (erealShiftScale α x y) := by
  simp [psi_def]

/-- Half-open interval membership predicate `l ≤ r / d ∧ r / d < u` for `l, u : EReal`, `d > 0`,
and `r : ℝ`. -/
def inScaledIco (l u : EReal) (d r : ℝ) : Prop :=
  l ≤ ((r / d : ℝ) : EReal) ∧ ((r / d : ℝ) : EReal) < u

/-- Defining formula for `inScaledIco`. -/
theorem inScaledIco_def (l u : EReal) (d r : ℝ) :
    inScaledIco l u d r ↔ l ≤ ((r / d : ℝ) : EReal) ∧ ((r / d : ℝ) : EReal) < u := Iff.rfl

/-- Finite endpoints characterization of `inScaledIco` for `0 < d`. -/
theorem inScaledIco_coe_coe {l u d r : ℝ} (hd : 0 < d) :
    inScaledIco (l : EReal) (u : EReal) d r ↔ l * d ≤ r ∧ r < u * d := by
  simp only [inScaledIco_def, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, le_div_iff₀ hd,
    div_lt_iff₀ hd]

/-- Left-unbounded characterization of `inScaledIco` for `0 < d`. -/
theorem inScaledIco_bot_coe {u d r : ℝ} (hd : 0 < d) :
    inScaledIco ⊥ (u : EReal) d r ↔ r < u * d := by
  simp only [inScaledIco_def, bot_le, true_and, EReal.coe_lt_coe_iff, div_lt_iff₀ hd]

/-- Right-unbounded characterization of `inScaledIco` for `0 < d`. -/
theorem inScaledIco_coe_top {l d r : ℝ} (hd : 0 < d) :
    inScaledIco (l : EReal) ⊤ d r ↔ l * d ≤ r := by
  simp only [inScaledIco_def, EReal.coe_lt_top, and_true, EReal.coe_le_coe_iff, le_div_iff₀ hd]

private lemma gaussianReal_Iic_eq_erfc {N₀ x : ℝ} (hN : 0 < N₀) :
    (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Iic x) =
      1 - TauCeti.Real.erfc (x / Real.sqrt N₀) / 2 := by
  let v : ℝ≥0 := ⟨N₀ / 2, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change N₀ / 2 = 0 at hv0
    linarith
  have h2v : Real.sqrt (2 * (v : ℝ)) = Real.sqrt N₀ := by
    change Real.sqrt (2 * (N₀ / 2)) = Real.sqrt N₀
    congr 1; ring
  have hcdf := TauCeti.Probability.cdf_gaussianReal_eq 0 hv x
  rw [ProbabilityTheory.cdf_eq_real] at hcdf
  change (gaussianReal 0 v).real (Iic x) = _
  rw [hcdf, sub_zero, h2v, TauCeti.Real.erfc_def]
  ring

/-- Probability that `n ∼ 𝒩(0, N₀ / 2)` lies in `Iio x` (`n < x`). -/
theorem gaussianReal_Iio_eq_erfc {N₀ x : ℝ} (hN : 0 < N₀) :
    (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Iio x) =
      1 - TauCeti.Real.erfc (x / Real.sqrt N₀) / 2 := by
  let v : ℝ≥0 := ⟨N₀ / 2, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change N₀ / 2 = 0 at hv0
    linarith
  have hnull : NullSingletonClass (gaussianReal 0 v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hsng : (gaussianReal 0 v).real {x} = 0 := by
    simp [Measure.real, hnull.measure_singleton x]
  have hunion : Iio x ∪ {x} = Iic x := Set.Iio_union_right
  have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have hm :=
    MeasureTheory.measureReal_union (μ := gaussianReal 0 v) hdisj (measurableSet_singleton x)
  rw [hunion, hsng, add_zero] at hm
  change (gaussianReal 0 v).real (Iio x) = _
  rw [← hm]
  exact gaussianReal_Iic_eq_erfc hN

/-- Probability that `n ∼ 𝒩(0, N₀ / 2)` lies in `Ici x` (`x ≤ n`). -/
theorem gaussianReal_Ici_eq_erfc {N₀ x : ℝ} (hN : 0 < N₀) :
    (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Ici x) =
      TauCeti.Real.erfc (x / Real.sqrt N₀) / 2 := by
  let v : ℝ≥0 := ⟨N₀ / 2, by positivity⟩
  have hv : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change N₀ / 2 = 0 at hv0
    linarith
  have hnull : NullSingletonClass (gaussianReal 0 v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hsng : (gaussianReal 0 v).real {x} = 0 := by
    simp [Measure.real, hnull.measure_singleton x]
  have hunion : Ioi x ∪ {x} = Ici x := Set.Ioi_union_left
  have hdisj : Disjoint (Ioi x) ({x} : Set ℝ) := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have hm :=
    MeasureTheory.measureReal_union (μ := gaussianReal 0 v) hdisj (measurableSet_singleton x)
  rw [hunion, hsng, add_zero] at hm
  have h2v : Real.sqrt (2 * (v : ℝ)) = Real.sqrt N₀ := by
    change Real.sqrt (2 * (N₀ / 2)) = Real.sqrt N₀
    congr 1; ring
  change (gaussianReal 0 v).real (Ici x) = _
  rw [hm, TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv x, sub_zero, h2v]

/-- Probability that `n ∼ 𝒩(0, N₀ / 2)` lies in `Ico a b` (`a ≤ n < b`) for `a ≤ b`. -/
theorem gaussianReal_Ico_eq_erfc {N₀ a b : ℝ} (hN : 0 < N₀) (hab : a ≤ b) :
    (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real (Ico a b) =
      (TauCeti.Real.erfc (a / Real.sqrt N₀) - TauCeti.Real.erfc (b / Real.sqrt N₀)) / 2 := by
  let v : ℝ≥0 := ⟨N₀ / 2, by positivity⟩
  have hdisj : Disjoint (Iio a) (Ico a b) := Set.disjoint_left.mpr fun x hx1 hx2 ↦
    not_lt_of_ge hx2.1 hx1
  have hunion : Iio a ∪ Ico a b = Iio b := Set.Iio_union_Ico_eq_Iio hab
  have hm := MeasureTheory.measureReal_union (μ := gaussianReal 0 v) hdisj measurableSet_Ico
  change (gaussianReal 0 v).real _ = _ at hm
  rw [hunion, gaussianReal_Iio_eq_erfc hN, gaussianReal_Iio_eq_erfc hN] at hm
  change (gaussianReal 0 v).real (Ico a b) = _
  linarith

/-- **Core Gaussian Interval Bridge**: For `n ∼ 𝒩(0, N₀ / 2)` (`N₀ > 0`), scale `d > 0`,
shift `s : ℝ`, and decision endpoints `l ≤ u` in `EReal` (with `(l, u) ≠ (⊥, ⊤)`), the
probability that `s * d + n` falls into the scaled half-open interval `[l * d, u * d)` equals
`(erfcEReal (erealShiftScale (d / √N₀) l (-s)) - erfcEReal (erealShiftScale (d / √N₀) u (-s))) / 2`.
-/
theorem gaussianReal_interval_eq_erfcEReal {N₀ d s : ℝ} {l u : EReal}
    (hN : 0 < N₀) (hd : 0 < d) (hlu : l ≤ u) (hne : ¬ (l = ⊥ ∧ u = ⊤)) :
    (gaussianReal 0 ⟨N₀ / 2, by positivity⟩).real {n : ℝ | inScaledIco l u d (s * d + n)} =
      (erfcEReal (erealShiftScale (d / Real.sqrt N₀) l (-s)) -
        erfcEReal (erealShiftScale (d / Real.sqrt N₀) u (-s))) / 2 := by
  cases l with
  | bot =>
    cases u with
    | bot =>
      have hemp : {n : ℝ | inScaledIco ⊥ (⊥ : EReal) d (s * d + n)} = ∅ := by
        ext n; simp [inScaledIco_def]
      simp [hemp]
    | top => exact False.elim (hne ⟨rfl, rfl⟩)
    | coe u₀ =>
      have hset : {n : ℝ | inScaledIco ⊥ (u₀ : EReal) d (s * d + n)} = Iio ((u₀ - s) * d) := by
        ext n
        simp only [Set.mem_ofPred_eq, inScaledIco_bot_coe hd, mem_Iio]
        constructor <;> intro h <;> linarith
      rw [hset, gaussianReal_Iio_eq_erfc hN]
      have harg : (u₀ - s) * d / Real.sqrt N₀ = d / Real.sqrt N₀ * (u₀ + -s) := by ring
      simp only [erealShiftScale_bot, erfcEReal_bot, erealShiftScale_coe, erfcEReal_coe, harg]
      ring
  | top =>
    cases u with
    | bot => exact False.elim (not_le_of_gt (by simp : (⊥ : EReal) < ⊤) hlu)
    | coe u₀ => exact False.elim (not_le_of_gt (EReal.coe_lt_top u₀) hlu)
    | top =>
      have hemp : {n : ℝ | inScaledIco ⊤ (⊤ : EReal) d (s * d + n)} = ∅ := by
        ext n; simp [inScaledIco_def]
      simp [hemp]
  | coe l₀ =>
    cases u with
    | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe l₀) hlu)
    | top =>
      have hset : {n : ℝ | inScaledIco (l₀ : EReal) ⊤ d (s * d + n)} = Ici ((l₀ - s) * d) := by
        ext n
        simp only [Set.mem_ofPred_eq, inScaledIco_coe_top hd, mem_Ici]
        constructor <;> intro h <;> linarith
      rw [hset, gaussianReal_Ici_eq_erfc hN]
      have harg : (l₀ - s) * d / Real.sqrt N₀ = d / Real.sqrt N₀ * (l₀ + -s) := by ring
      simp only [erealShiftScale_coe, erfcEReal_coe, erealShiftScale_top, erfcEReal_top, harg]
      ring
    | coe u₀ =>
      have hl₀u₀ : l₀ ≤ u₀ := EReal.coe_le_coe_iff.mp hlu
      have hset : {n : ℝ | inScaledIco (l₀ : EReal) (u₀ : EReal) d (s * d + n)} =
          Ico ((l₀ - s) * d) ((u₀ - s) * d) := by
        ext n
        simp only [Set.mem_ofPred_eq, inScaledIco_coe_coe hd, mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset, gaussianReal_Ico_eq_erfc hN (by nlinarith)]
      have harg1 : (l₀ - s) * d / Real.sqrt N₀ = d / Real.sqrt N₀ * (l₀ + -s) := by ring
      have harg2 : (u₀ - s) * d / Real.sqrt N₀ = d / Real.sqrt N₀ * (u₀ + -s) := by ring
      simp only [erealShiftScale_coe, erfcEReal_coe, harg1, harg2]

end Papers.arxiv_2012_03422
