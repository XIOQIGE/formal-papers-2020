module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Order

/-!
# Definitions for Value and Set Sharing with Linear Difference Polynomials

Core definitions, counting functions, small-function predicates, linear difference polynomials,
and the Banerjee--Ahamed uniqueness polynomial setup from `main.tex`
(`arXiv:2009.12854v1`).

## Main declarations

* `Papers.arxiv_2009_12854.valueMultiplicity`, `Papers.arxiv_2009_12854.weightedValuePoints`,
  `Papers.arxiv_2009_12854.SharesValue`, `Papers.arxiv_2009_12854.weightedSetPoints`,
  `Papers.arxiv_2009_12854.SharesSet`
* `Papers.arxiv_2009_12854.countingFn`, `Papers.arxiv_2009_12854.reducedCountingFn`,
  `Papers.arxiv_2009_12854.countingFnPred`, `Papers.arxiv_2009_12854.reducedCountingFnPred`,
  `Papers.arxiv_2009_12854.countingFnTwo`, `Papers.arxiv_2009_12854.diffMultCountingFn`,
  `Papers.arxiv_2009_12854.nonTargetDerivCountingFn`
* `Papers.arxiv_2009_12854.IsSmallFunction`, `Papers.arxiv_2009_12854.evalLinearDiffPoly`,
  `Papers.arxiv_2009_12854.IsLinearDiffCoeffs`, `Papers.arxiv_2009_12854.remark_1_1`
* `Papers.arxiv_2009_12854.polyP`, `Papers.arxiv_2009_12854.ratW`,
  `Papers.arxiv_2009_12854.gammaVal`, `Papers.arxiv_2009_12854.gammaValCorrected`,
  `Papers.arxiv_2009_12854.IsOmegaRoot`, `Papers.arxiv_2009_12854.IsPolyParams`,
  `Papers.arxiv_2009_12854.IsPolyParamsCorrected`, `Papers.arxiv_2009_12854.fnH`,
  `Papers.arxiv_2009_12854.fnV`

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 57--70: small functions `S(f)`, `E_f(S)`, `\overline{E}_f(S)`, weighted sharing
    `E_k(a, f)`, `E_f(S, k)`, forward differences `\Delta_p f` and `\Delta_p^n f`.
  - Lines 77--86: restricted counting functions `N(r, a; f | ...)`, `N_2(r, a; f)`,
    `\overline{N}_*(r, a; f, g)`.
  - Lines 97--103 (`\label{e1.1a}`--`\label{r1.1}`): `L(z, f)` and `Remark 1.1`.
  - Lines 127--134 (`\label{e1.1}`--`\label{e1.1g}`): `P(z)`, `W(z)`, `\gamma_j`, `\beta_j`.
  - Line 170: `F = W(f)`, `G = W(L(z, f))`, `H`, `V`.

## Formalization Notes

* Line 127 omits `\omega_j^{-n}` in `\gamma_j = -\frac{1}{n}(2bm\omega_j^{2m} + cm\omega_j^m)`;
  both literal `gammaVal` and corrected `gammaValCorrected` are defined here.
-/

public section

open Filter Function MeromorphicOn Metric Real Set ValueDistribution
open scoped fwdDiff

namespace Papers.arxiv_2009_12854

/-! ### Target Divisors, Multiplicities, and Weighted Sharing -/

section WeightedSharing

/-- Divisor on `ℂ` encoding the `a`-points of `f : ℂ → ℂ` for `a : WithTop ℂ`:
`(divisor f univ)⁻` when `a = ⊤`, and `(divisor (fun z ↦ f z - a₀) univ)⁺` when `a = a₀`. -/
noncomputable def targetDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  a.recTopCoe (divisor f univ)⁻ fun a₀ ↦ (divisor (fun z ↦ f z - a₀) univ)⁺

/-- Definitional formula for `targetDivisor`. -/
theorem targetDivisor_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    targetDivisor f a =
      a.recTopCoe (divisor f univ)⁻ fun a₀ ↦ (divisor (fun z ↦ f z - a₀) univ)⁺ := by
  unfold targetDivisor; rfl

@[simp]
theorem targetDivisor_top (f : ℂ → ℂ) :
    targetDivisor f ⊤ = (divisor f univ)⁻ := by
  unfold targetDivisor; rfl

@[simp]
theorem targetDivisor_coe (f : ℂ → ℂ) (a₀ : ℂ) :
    targetDivisor f (a₀ : WithTop ℂ) = (divisor (fun z ↦ f z - a₀) univ)⁺ := by
  unfold targetDivisor; rfl

@[simp]
theorem targetDivisor_zero (f : ℂ → ℂ) :
    targetDivisor f 0 = (divisor f univ)⁺ := by
  rw [← WithTop.coe_zero, targetDivisor_coe]
  simp

theorem targetDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ targetDivisor f a := by
  cases a with
  | top => simp [targetDivisor_top]
  | coe a₀ => simp [targetDivisor_coe]

theorem targetDivisor_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) : targetDivisor f a = targetDivisor g a := by
  cases a with
  | top =>
    simp only [targetDivisor_top]
    rw [divisor_congr_codiscreteWithin (codiscreteWithin_mono (subset_univ _) hfg) isOpen_univ]
  | coe a₀ =>
    simp only [targetDivisor_coe]
    have hsub : (fun z ↦ f z - a₀) =ᶠ[codiscrete ℂ] (fun z ↦ g z - a₀) :=
      hfg.mono fun z hz ↦ by simp [hz]
    rw [divisor_congr_codiscreteWithin (codiscreteWithin_mono (subset_univ _) hsub) isOpen_univ]

/-- Multiplicity of `a : WithTop ℂ` as a value (or pole, when `a = ⊤`) of `f` at `z : ℂ`. -/
noncomputable def valueMultiplicity (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) : ℕ :=
  (targetDivisor f a z).toNat

/-- Definitional formula for `valueMultiplicity`. -/
theorem valueMultiplicity_def (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity f a z = (targetDivisor f a z).toNat := by
  unfold valueMultiplicity; rfl

@[simp]
theorem valueMultiplicity_top_eq_poleMultiplicity (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f ⊤ z = poleMultiplicity f z := by
  rw [valueMultiplicity_def, targetDivisor_top, poleMultiplicity_def,
    Function.locallyFinsuppWithin.negPart_apply, negPart_def]
  omega

@[simp]
theorem valueMultiplicity_coe_eq_zeroMultiplicity (f : ℂ → ℂ) (a₀ z : ℂ) :
    valueMultiplicity f (a₀ : WithTop ℂ) z = zeroMultiplicity (fun w ↦ f w - a₀) z := by
  rw [valueMultiplicity_def, targetDivisor_coe, zeroMultiplicity_def,
    Function.locallyFinsuppWithin.posPart_apply, posPart_def]
  omega

@[simp]
theorem valueMultiplicity_const (c : ℂ) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity (fun _ ↦ c) a z = 0 := by
  cases a with
  | top => simp
  | coe a₀ =>
    simp only [valueMultiplicity_coe_eq_zeroMultiplicity]
    exact zeroMultiplicity_const (c - a₀) z

theorem int_cast_valueMultiplicity (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    (valueMultiplicity f a z : ℤ) = targetDivisor f a z := by
  rw [valueMultiplicity_def]
  exact Int.toNat_of_nonneg (targetDivisor_nonneg f a z)

theorem valueMultiplicity_pos_iff (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    0 < valueMultiplicity f a z ↔ 0 < targetDivisor f a z := by
  rw [← int_cast_valueMultiplicity f a z]
  omega

theorem valueMultiplicity_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (z : ℂ) : valueMultiplicity f a z = valueMultiplicity g a z := by
  simp only [valueMultiplicity_def, targetDivisor_congr_codiscrete hfg a]

theorem valueMultiplicity_eq_zero_of_ne_of_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    {a b : WithTop ℂ} (hab : a ≠ b) {z : ℂ} (ha : 0 < valueMultiplicity f a z) :
    valueMultiplicity f b z = 0 := by
  by_contra! hne
  have hb : 0 < valueMultiplicity f b z := Nat.pos_of_ne_zero hne
  rw [valueMultiplicity_pos_iff] at ha hb
  cases a with
  | top =>
    cases b with
    | top => exact hab rfl
    | coe b₀ =>
      rw [targetDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def] at ha
      rw [targetDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hb
      have hf_neg : divisor f univ z < 0 := by omega
      have hb_pos : 0 < divisor (fun w ↦ f w - b₀) univ z := by omega
      have hord_f : meromorphicOrderAt f z < 0 := by
        rw [divisor_apply hf.meromorphicOn (mem_univ z)] at hf_neg
        cases ho : meromorphicOrderAt f z with
        | top => simp [ho] at hf_neg
        | coe n => rw [ho, WithTop.untop₀_coe] at hf_neg; exact WithTop.coe_lt_coe.mpr hf_neg
      have hsub_eq : (fun w ↦ f w - b₀) = f + fun _ ↦ -b₀ := by
        ext w; simp [sub_eq_add_neg]
      have hm_sub : Meromorphic (fun w ↦ f w - b₀) := hf.fun_sub (Meromorphic.const b₀)
      have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ -b₀) z :=
        hord_f.trans_le (analyticAt_const (v := -b₀)).meromorphicOrderAt_nonneg
      have hord_eq : meromorphicOrderAt (fun w ↦ f w - b₀) z = meromorphicOrderAt f z := by
        rw [hsub_eq, meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const (-b₀) z) hlt]
      rw [divisor_apply hm_sub.meromorphicOn (mem_univ z), hord_eq,
        ← divisor_apply hf.meromorphicOn (mem_univ z)] at hb_pos
      omega
  | coe a₀ =>
    cases b with
    | top =>
      rw [targetDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def] at ha
      rw [targetDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def] at hb
      have hf_neg : divisor f univ z < 0 := by omega
      have ha_pos : 0 < divisor (fun w ↦ f w - a₀) univ z := by omega
      have hord_f : meromorphicOrderAt f z < 0 := by
        rw [divisor_apply hf.meromorphicOn (mem_univ z)] at hf_neg
        cases ho : meromorphicOrderAt f z with
        | top => simp [ho] at hf_neg
        | coe n => rw [ho, WithTop.untop₀_coe] at hf_neg; exact WithTop.coe_lt_coe.mpr hf_neg
      have hsub_eq : (fun w ↦ f w - a₀) = f + fun _ ↦ -a₀ := by
        ext w; simp [sub_eq_add_neg]
      have hm_sub : Meromorphic (fun w ↦ f w - a₀) := hf.fun_sub (Meromorphic.const a₀)
      have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ -a₀) z :=
        hord_f.trans_le (analyticAt_const (v := -a₀)).meromorphicOrderAt_nonneg
      have hord_eq : meromorphicOrderAt (fun w ↦ f w - a₀) z = meromorphicOrderAt f z := by
        rw [hsub_eq, meromorphicOrderAt_add_eq_left_of_lt (Meromorphic.const (-a₀) z) hlt]
      rw [divisor_apply hm_sub.meromorphicOn (mem_univ z), hord_eq,
        ← divisor_apply hf.meromorphicOn (mem_univ z)] at ha_pos
      omega
    | coe b₀ =>
      have hne' : a₀ ≠ b₀ := fun h ↦ hab (congrArg WithTop.some h)
      rw [targetDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def] at ha hb
      have ha_pos : 0 < divisor (fun w ↦ f w - a₀) univ z := by omega
      have hb_pos : 0 < divisor (fun w ↦ f w - b₀) univ z := by omega
      have hm1 : Meromorphic (fun w ↦ f w - a₀) := hf.fun_sub (Meromorphic.const a₀)
      have hm2 : Meromorphic (fun w ↦ b₀ - f w) := (Meromorphic.const b₀).fun_sub hf
      have ho1 : (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ f w - a₀) z := by
        rw [divisor_apply hm1.meromorphicOn (mem_univ z)] at ha_pos
        cases ho : meromorphicOrderAt (fun w ↦ f w - a₀) z with
        | top => exact le_top
        | coe n => rw [ho, WithTop.untop₀_coe] at ha_pos; exact WithTop.coe_le_coe.mpr (by omega)
      have ho2 : (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ b₀ - f w) z := by
        have hneg : (fun w ↦ b₀ - f w) = -(fun w ↦ f w - b₀) := by ext w; simp
        rw [hneg, ← meromorphicOrderAt_neg]
        rw [divisor_apply (hf.fun_sub (Meromorphic.const b₀)).meromorphicOn (mem_univ z)] at hb_pos
        cases ho : meromorphicOrderAt (fun w ↦ f w - b₀) z with
        | top => exact le_top
        | coe n => rw [ho, WithTop.untop₀_coe] at hb_pos; exact WithTop.coe_le_coe.mpr (by omega)
      have hdiff_eq : (fun _ : ℂ ↦ b₀ - a₀) = (fun w ↦ f w - a₀) + (fun w ↦ b₀ - f w) := by
        ext w; simp
      have hdiff_ge : (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ b₀ - a₀) z := by
        rw [hdiff_eq]
        exact (le_min ho1 ho2).trans (meromorphicOrderAt_add (hm1 z) (hm2 z))
      have hord_c : meromorphicOrderAt (fun _ : ℂ ↦ b₀ - a₀) z = 0 := by
        rw [meromorphicOrderAt_const, ite_eq_right (sub_ne_zero.mpr hne'.symm)]
      rw [hord_c] at hdiff_ge
      exact absurd (WithTop.coe_le_coe.mp hdiff_ge) (by omega)

/-- Multiplicity truncation for Lahiri's weighted sharing: `m` if `m ≤ k` and `k + 1` if `m > k`
(or `m` when `k = ⊤`). -/
def truncatedMult (k : WithTop ℕ) (m : ℕ) : ℕ :=
  k.recTopCoe m fun k₀ ↦ min m (k₀ + 1)

/-- Definitional formula for `truncatedMult`. -/
theorem truncatedMult_def (k : WithTop ℕ) (m : ℕ) :
    truncatedMult k m = k.recTopCoe m fun k₀ ↦ min m (k₀ + 1) := by
  unfold truncatedMult; rfl

@[simp]
theorem truncatedMult_top (m : ℕ) : truncatedMult ⊤ m = m := by
  unfold truncatedMult; rfl

@[simp]
theorem truncatedMult_coe (k₀ m : ℕ) :
    truncatedMult (k₀ : WithTop ℕ) m = min m (k₀ + 1) := by
  unfold truncatedMult; rfl

@[simp]
theorem truncatedMult_zero_right (k : WithTop ℕ) : truncatedMult k 0 = 0 := by
  cases k <;> simp

theorem truncatedMult_le (k : WithTop ℕ) (m : ℕ) : truncatedMult k m ≤ m := by
  cases k with
  | top => simp
  | coe k₀ => simp

theorem truncatedMult_pos_iff (k : WithTop ℕ) (m : ℕ) : 0 < truncatedMult k m ↔ 0 < m := by
  cases k with
  | top => simp
  | coe k₀ => simp [lt_min_iff]

/-- The set `E_k(a, f)` represented in `ℂ × ℕ`: `(z, i) ∈ E_k(a, f)` iff `i` is strictly below
the weight-`k` truncated multiplicity of `f - a` at `z`. -/
noncomputable def weightedValuePoints (k : WithTop ℕ) (a : WithTop ℂ) (f : ℂ → ℂ) :
    Set (ℂ × ℕ) :=
  {p | p.2 < truncatedMult k (valueMultiplicity f a p.1)}

/-- Definitional formula for `weightedValuePoints`. -/
theorem weightedValuePoints_def (k : WithTop ℕ) (a : WithTop ℂ) (f : ℂ → ℂ) :
    weightedValuePoints k a f = {p | p.2 < truncatedMult k (valueMultiplicity f a p.1)} := by
  unfold weightedValuePoints; rfl

@[simp]
theorem mem_weightedValuePoints (k : WithTop ℕ) (a : WithTop ℂ) (f : ℂ → ℂ) (p : ℂ × ℕ) :
    p ∈ weightedValuePoints k a f ↔ p.2 < truncatedMult k (valueMultiplicity f a p.1) := by
  rw [weightedValuePoints_def]; rfl

/-- Two meromorphic functions `f, g` share the value `a : WithTop ℂ` with weight `k : WithTop ℕ`,
denoted `(a, k)`, iff `E_k(a, f) = E_k(a, g)`. -/
def SharesValue (f g : ℂ → ℂ) (a : WithTop ℂ) (k : WithTop ℕ) : Prop :=
  weightedValuePoints k a f = weightedValuePoints k a g

/-- Definitional characterization of `SharesValue`. -/
theorem sharesValue_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : WithTop ℕ) :
    SharesValue f g a k ↔ weightedValuePoints k a f = weightedValuePoints k a g := by
  unfold SharesValue; rfl

theorem sharesValue_iff (f g : ℂ → ℂ) (a : WithTop ℂ) (k : WithTop ℕ) :
    SharesValue f g a k ↔
      ∀ z : ℂ, truncatedMult k (valueMultiplicity f a z) =
        truncatedMult k (valueMultiplicity g a z) := by
  rw [sharesValue_def, Set.ext_iff]
  constructor
  · intro h z
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (z, truncatedMult k (valueMultiplicity f a z)) ∈ weightedValuePoints k a f :=
        (h (z, truncatedMult k (valueMultiplicity f a z))).mpr
          ((mem_weightedValuePoints _ _ _ _).mpr hlt)
      rw [mem_weightedValuePoints] at hmem
      exact lt_irrefl _ hmem
    · have hmem : (z, truncatedMult k (valueMultiplicity g a z)) ∈ weightedValuePoints k a g :=
        (h (z, truncatedMult k (valueMultiplicity g a z))).mp
          ((mem_weightedValuePoints _ _ _ _).mpr hgt)
      rw [mem_weightedValuePoints] at hmem
      exact lt_irrefl _ hmem
  · intro h ⟨z, i⟩
    simp [mem_weightedValuePoints, h z]

theorem SharesValue.symm {f g : ℂ → ℂ} {a : WithTop ℂ} {k : WithTop ℕ}
    (h : SharesValue f g a k) : SharesValue g f a k := by
  rw [sharesValue_def] at h ⊢; exact h.symm

theorem SharesValue.trans {f g h : ℂ → ℂ} {a : WithTop ℂ} {k : WithTop ℕ}
    (h₁ : SharesValue f g a k) (h₂ : SharesValue g h a k) : SharesValue f h a k := by
  rw [sharesValue_def] at h₁ h₂ ⊢; exact h₁.trans h₂

theorem SharesValue.mono {f g : ℂ → ℂ} {a : WithTop ℂ} {p k : WithTop ℕ} (hpk : p ≤ k)
    (h : SharesValue f g a k) : SharesValue f g a p := by
  rw [sharesValue_iff] at h ⊢
  intro z
  have hz := h z
  cases k with
  | top =>
    cases p with
    | top => exact hz
    | coe p₀ =>
      simp only [truncatedMult_top] at hz
      rw [hz]
  | coe k₀ =>
    cases p with
    | top => exact absurd (top_le_iff.mp hpk) (by simp)
    | coe p₀ =>
      have hp : p₀ ≤ k₀ := WithTop.coe_le_coe.mp hpk
      simp only [ENat.some_eq_natCast, truncatedMult_coe] at hz ⊢
      omega

theorem sharesValue_zero_iff (f g : ℂ → ℂ) (a : WithTop ℂ) :
    SharesValue f g a 0 ↔ ∀ z : ℂ, 0 < valueMultiplicity f a z ↔ 0 < valueMultiplicity g a z := by
  rw [sharesValue_iff]
  refine forall_congr' fun z ↦ ?_
  have hz : (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) := rfl
  rw [hz, truncatedMult_coe, truncatedMult_coe]
  omega

/-- The weighted point set `E_f(S, k) = ⋃ a ∈ S, E_k(a, f)` for `S : Set (WithTop ℂ)`. -/
noncomputable def weightedSetPoints (f : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : WithTop ℕ) :
    Set (ℂ × ℕ) :=
  ⋃ a ∈ S, weightedValuePoints k a f

/-- Definitional formula for `weightedSetPoints`. -/
theorem weightedSetPoints_def (f : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : WithTop ℕ) :
    weightedSetPoints f S k = ⋃ a ∈ S, weightedValuePoints k a f := by
  unfold weightedSetPoints; rfl

@[simp]
theorem mem_weightedSetPoints (f : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : WithTop ℕ) (p : ℂ × ℕ) :
    p ∈ weightedSetPoints f S k ↔
      ∃ a ∈ S, p.2 < truncatedMult k (valueMultiplicity f a p.1) := by
  simp [weightedSetPoints_def]

@[simp]
theorem weightedSetPoints_singleton (f : ℂ → ℂ) (a : WithTop ℂ) (k : WithTop ℕ) :
    weightedSetPoints f {a} k = weightedValuePoints k a f := by
  ext p; simp

/-- Two functions `f, g` share a set `S : Set (WithTop ℂ)` with weight `k` iff
`E_f(S, k) = E_g(S, k)`. -/
def SharesSet (f g : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : WithTop ℕ) : Prop :=
  weightedSetPoints f S k = weightedSetPoints g S k

/-- Definitional characterization of `SharesSet`. -/
theorem sharesSet_def (f g : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : WithTop ℕ) :
    SharesSet f g S k ↔ weightedSetPoints f S k = weightedSetPoints g S k := by
  unfold SharesSet; rfl

@[simp]
theorem sharesSet_singleton_iff (f g : ℂ → ℂ) (a : WithTop ℂ) (k : WithTop ℕ) :
    SharesSet f g {a} k ↔ SharesValue f g a k := by
  simp [sharesSet_def, sharesValue_def]

theorem SharesSet.mono {f g : ℂ → ℂ} {S : Set (WithTop ℂ)} {p k : WithTop ℕ} (hpk : p ≤ k)
    (h : SharesSet f g S k) : SharesSet f g S p := by
  rw [sharesSet_def, Set.ext_iff] at h ⊢
  intro ⟨z, i⟩
  have hz := h (z, i)
  simp only [mem_weightedSetPoints] at hz ⊢
  cases p with
  | top =>
    have hk : k = ⊤ := top_le_iff.mp hpk
    subst hk; exact hz
  | coe p₀ =>
    cases k with
    | top =>
      simp only [ENat.some_eq_natCast, truncatedMult_coe, truncatedMult_top, lt_min_iff] at hz ⊢
      constructor
      · rintro ⟨a, haS, hia, hip⟩
        obtain ⟨b, hbS, hib⟩ := hz.mp ⟨a, haS, hia⟩
        exact ⟨b, hbS, hib, hip⟩
      · rintro ⟨b, hbS, hib, hip⟩
        obtain ⟨a, haS, hia⟩ := hz.mpr ⟨b, hbS, hib⟩
        exact ⟨a, haS, hia, hip⟩
    | coe k₀ =>
      have hp : p₀ ≤ k₀ := WithTop.coe_le_coe.mp hpk
      simp only [ENat.some_eq_natCast, truncatedMult_coe, lt_min_iff] at hz ⊢
      constructor
      · rintro ⟨a, haS, hia, hip⟩
        obtain ⟨b, hbS, hib, _⟩ := hz.mp ⟨a, haS, hia, by omega⟩
        exact ⟨b, hbS, hib, hip⟩
      · rintro ⟨b, hbS, hib, hip⟩
        obtain ⟨a, haS, hia, _⟩ := hz.mpr ⟨b, hbS, hib, by omega⟩
        exact ⟨a, haS, hia, hip⟩

end WeightedSharing

/-! ### Restricted, Twice-Truncated, and Shared-Multiplicity Counting Functions -/

section CountingFunctions

/-- Mask a divisor `D : Function.locallyFinsupp ℂ ℤ` by retaining only points where `0 < D z`
and returning `w (D z).toNat`, preserving locally finite support. -/
noncomputable def maskDivisor (w : ℕ → ℤ) (D : Function.locallyFinsupp ℂ ℤ) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z := if 0 < D z then w (D z).toNat else 0
  supportWithinDomain' _ _ := trivial
  supportLocallyFiniteWithinDomain' z hz :=
    let ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain z hz
    ⟨t, ht, hfin.subset fun x hx ↦ ⟨hx.1, by
      intro h0
      apply hx.2
      simp [h0]⟩⟩

@[simp]
theorem maskDivisor_apply (w : ℕ → ℤ) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    maskDivisor w D z = if 0 < D z then w (D z).toNat else 0 := by
  unfold maskDivisor; rfl

/-- Divisor mask retaining positive multiplicities satisfying `P : ℕ → Prop`. -/
noncomputable def filterDivisor (P : ℕ → Prop) (D : Function.locallyFinsupp ℂ ℤ) :
    Function.locallyFinsupp ℂ ℤ :=
  let _ := Classical.propDecidable
  maskDivisor (fun m ↦ if P m then (m : ℤ) else 0) D

@[simp]
theorem filterDivisor_apply (P : ℕ → Prop) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    filterDivisor P D z =
      let _ := Classical.propDecidable (P (D z).toNat)
      if 0 < D z ∧ P (D z).toNat then D z else 0 := by
  classical
  unfold filterDivisor
  rw [maskDivisor_apply]
  by_cases h1 : 0 < D z <;> by_cases h2 : P (D z).toNat
  · simp [h1, h2, Int.toNat_of_nonneg h1.le]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Reduced divisor mask returning `1` when `0 < D z ∧ P (D z).toNat`, else `0`. -/
noncomputable def reducedFilterDivisor (P : ℕ → Prop) (D : Function.locallyFinsupp ℂ ℤ) :
    Function.locallyFinsupp ℂ ℤ :=
  let _ := Classical.propDecidable
  maskDivisor (fun m ↦ if P m then 1 else 0) D

@[simp]
theorem reducedFilterDivisor_apply (P : ℕ → Prop) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    reducedFilterDivisor P D z =
      let _ := Classical.propDecidable (P (D z).toNat)
      if 0 < D z ∧ P (D z).toNat then 1 else 0 := by
  classical
  unfold reducedFilterDivisor
  rw [maskDivisor_apply]
  by_cases h1 : 0 < D z <;> by_cases h2 : P (D z).toNat <;> simp [h1, h2]

/-- Nevanlinna counting function `N(r, a; f)` using `ValueDistribution.logCounting`. -/
noncomputable def countingFn (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  ValueDistribution.logCounting f a

/-- Reduced Nevanlinna counting function `\overline{N}(r, a; f)` using
`ValueDistribution.truncatedLogCounting`. -/
noncomputable def reducedCountingFn (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  ValueDistribution.truncatedLogCounting f a

/-- Restricted counting function `N(r, a; f | P)` counting `a`-points of `f` whose multiplicity
satisfies `P : ℕ → Prop`, counted with multiplicity. -/
noncomputable def countingFnPred (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) : ℝ → ℝ :=
  (filterDivisor P (targetDivisor f a)).logCounting

/-- Reduced restricted counting function `\overline{N}(r, a; f | P)` counting `a`-points of `f`
whose multiplicity satisfies `P : ℕ → Prop`, counted once each. -/
noncomputable def reducedCountingFnPred (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) : ℝ → ℝ :=
  (reducedFilterDivisor P (targetDivisor f a)).logCounting

/-- Twice-truncated counting function
`N_2(r, a; f) = \overline{N}(r, a; f) + \overline{N}(r, a; f | ≥ 2)`. -/
noncomputable def countingFnTwo (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  reducedCountingFn f a r + reducedCountingFnPred f a (2 ≤ ·) r

/-- Pointwise multiplicity-difference divisor for `\overline{N}_*(r, a; f, g)`. -/
noncomputable def diffMultDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z :=
    if 0 < valueMultiplicity f a z ∧ valueMultiplicity f a z ≠ valueMultiplicity g a z then
      1
    else 0
  supportWithinDomain' _ _ := trivial
  supportLocallyFiniteWithinDomain' z hz :=
    let ⟨t, ht, hfin⟩ := (targetDivisor f a).supportLocallyFiniteWithinDomain z hz
    ⟨t, ht, hfin.subset fun x hx ↦ ⟨hx.1, by
      intro h0
      apply hx.2
      have hvm : valueMultiplicity f a x = 0 := by simp [valueMultiplicity_def, h0]
      simp [hvm]⟩⟩

@[simp]
theorem diffMultDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    diffMultDivisor f g a z =
      if 0 < valueMultiplicity f a z ∧ valueMultiplicity f a z ≠ valueMultiplicity g a z then
        1
      else 0 := by
  unfold diffMultDivisor; rfl

/-- Counting function `\overline{N}_*(r, a; f, g)` of `a`-points of `f` whose multiplicity
differs from that of `g`. -/
noncomputable def diffMultCountingFn (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (diffMultDivisor f g a).logCounting

/-- Non-target reduced ramification divisor `\overline{D}_0(0; f')`: indicator of zeros of
`deriv f` where `f` is regular (`0 ≤ divisor f univ z`) and omits every `b ∈ S`. -/
noncomputable def nonTargetDerivDivisor (f : ℂ → ℂ) (S : Finset ℂ) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z :=
    let _ := Classical.propDecidable
    if 0 < divisor (deriv f) univ z ∧ 0 ≤ divisor f univ z ∧
        ∀ b ∈ S, divisor (fun w ↦ f w - b) univ z ≤ 0 then
      1
    else 0
  supportWithinDomain' _ _ := trivial
  supportLocallyFiniteWithinDomain' z hz :=
    let ⟨t, ht, hfin⟩ := (divisor (deriv f) univ).supportLocallyFiniteWithinDomain z hz
    ⟨t, ht, hfin.subset fun x hx ↦ ⟨hx.1, by
      intro h0
      apply hx.2
      simp [h0]⟩⟩

@[simp]
theorem nonTargetDerivDivisor_apply (f : ℂ → ℂ) (S : Finset ℂ) (z : ℂ) :
    nonTargetDerivDivisor f S z =
      let _ := Classical.propDecidable
      if 0 < divisor (deriv f) univ z ∧ 0 ≤ divisor f univ z ∧
          ∀ b ∈ S, divisor (fun w ↦ f w - b) univ z ≤ 0 then
        1
      else 0 := by
  unfold nonTargetDerivDivisor; rfl

/-- Counting function `\overline{N}_0(r, 0; f')` of zeros of `f'` avoiding poles of `f` and
`b`-points of `f` for `b ∈ S`. -/
noncomputable def nonTargetDerivCountingFn (f : ℂ → ℂ) (S : Finset ℂ) : ℝ → ℝ :=
  (nonTargetDerivDivisor f S).logCounting

theorem countingFn_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    countingFn f a = ValueDistribution.logCounting f a := by
  unfold countingFn; rfl

theorem reducedCountingFn_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    reducedCountingFn f a = ValueDistribution.truncatedLogCounting f a := by
  unfold reducedCountingFn; rfl

theorem countingFnPred_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    countingFnPred f a P = (filterDivisor P (targetDivisor f a)).logCounting := by
  unfold countingFnPred; rfl

theorem reducedCountingFnPred_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    reducedCountingFnPred f a P = (reducedFilterDivisor P (targetDivisor f a)).logCounting := by
  unfold reducedCountingFnPred; rfl

theorem countingFnTwo_def (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingFnTwo f a r = reducedCountingFn f a r + reducedCountingFnPred f a (2 ≤ ·) r := by
  unfold countingFnTwo; rfl

theorem diffMultCountingFn_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    diffMultCountingFn f g a = (diffMultDivisor f g a).logCounting := by
  unfold diffMultCountingFn; rfl

theorem nonTargetDerivCountingFn_def (f : ℂ → ℂ) (S : Finset ℂ) :
    nonTargetDerivCountingFn f S = (nonTargetDerivDivisor f S).logCounting := by
  unfold nonTargetDerivCountingFn; rfl

theorem countingFn_eq_targetDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    countingFn f a = (targetDivisor f a).logCounting := by
  cases a with
  | top => simp [countingFn_def, targetDivisor_top, logCounting_top]
  | coe a₀ => simp [countingFn_def, targetDivisor_coe, logCounting_coe]

theorem reducedCountingFn_eq_truncate (f : ℂ → ℂ) (a : WithTop ℂ) :
    reducedCountingFn f a = (targetDivisor f a).truncate₁.logCounting := by
  cases a with
  | top => simp [reducedCountingFn_def, targetDivisor_top, truncatedLogCounting_top]
  | coe a₀ => simp [reducedCountingFn_def, targetDivisor_coe, truncatedLogCounting_coe]

private lemma logCounting_nonneg_of_nonneg {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    {r : ℝ} (hr : 1 ≤ r) : 0 ≤ Function.locallyFinsuppWithin.logCounting D r :=
  Function.locallyFinsuppWithin.logCounting_nonneg hD hr

private lemma logCounting_le_of_le {D₁ D₂ : Function.locallyFinsupp ℂ ℤ} (hD : D₁ ≤ D₂)
    {r : ℝ} (hr : 1 ≤ r) :
    Function.locallyFinsuppWithin.logCounting D₁ r ≤
      Function.locallyFinsuppWithin.logCounting D₂ r :=
  Function.locallyFinsuppWithin.logCounting_le hD hr

theorem countingFnPred_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    {r : ℝ} (hr : 1 ≤ r) : 0 ≤ countingFnPred f a P r := by
  classical
  rw [countingFnPred_def]
  refine logCounting_nonneg_of_nonneg (fun z ↦ ?_) hr
  simp only [filterDivisor_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  split_ifs with h <;> [exact h.1.le; exact le_rfl]

theorem reducedCountingFnPred_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    {r : ℝ} (hr : 1 ≤ r) : 0 ≤ reducedCountingFnPred f a P r := by
  classical
  rw [reducedCountingFnPred_def]
  refine logCounting_nonneg_of_nonneg (fun z ↦ ?_) hr
  simp only [reducedFilterDivisor_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  split_ifs <;> omega

theorem diffMultCountingFn_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) : 0 ≤ diffMultCountingFn f g a r := by
  rw [diffMultCountingFn_def]
  refine logCounting_nonneg_of_nonneg (fun z ↦ ?_) hr
  simp only [diffMultDivisor_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  split_ifs <;> omega

theorem nonTargetDerivCountingFn_nonneg (f : ℂ → ℂ) (S : Finset ℂ)
    {r : ℝ} (hr : 1 ≤ r) : 0 ≤ nonTargetDerivCountingFn f S r := by
  classical
  rw [nonTargetDerivCountingFn_def]
  refine logCounting_nonneg_of_nonneg (fun z ↦ ?_) hr
  simp only [nonTargetDerivDivisor_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  split_ifs <;> omega

theorem countingFnTwo_eq_min_two (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingFnTwo f a r =
      (maskDivisor (fun m ↦ (min m 2 : ℤ)) (targetDivisor f a)).logCounting r := by
  classical
  rw [countingFnTwo_def, reducedCountingFn_eq_truncate, reducedCountingFnPred_def,
    ← Pi.add_apply, ← map_add]
  refine congrArg (fun D ↦ Function.locallyFinsuppWithin.logCounting D r) ?_
  ext z
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_apply,
    reducedFilterDivisor_apply, maskDivisor_apply]
  have hnn : 0 ≤ targetDivisor f a z := by
    simpa only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] using
      targetDivisor_nonneg f a z
  split_ifs <;> omega

theorem countingFnTwo_le_countingFn (f : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    countingFnTwo f a r ≤ countingFn f a r := by
  rw [countingFnTwo_eq_min_two, countingFn_eq_targetDivisor]
  refine logCounting_le_of_le (fun z ↦ ?_) hr
  simp only [maskDivisor_apply]
  have hnn : 0 ≤ targetDivisor f a z := by
    simpa only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] using
      targetDivisor_nonneg f a z
  split_ifs <;> omega

theorem countingFnTwo_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ countingFnTwo f a r := by
  rw [countingFnTwo_def, reducedCountingFn_def]
  exact add_nonneg (truncatedLogCounting_nonneg hr) (reducedCountingFnPred_nonneg f a _ hr)

theorem countingFnTwo_le_two_mul_reduced (f : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    countingFnTwo f a r ≤ 2 * reducedCountingFn f a r := by
  rw [countingFnTwo_eq_min_two, reducedCountingFn_eq_truncate,
    show (2 : ℝ) * (targetDivisor f a).truncate₁.logCounting r =
      ((2 : ℕ) • (targetDivisor f a).truncate₁.logCounting) r from by
        rw [Pi.smul_apply, nsmul_eq_mul]; norm_num,
    ← map_nsmul]
  refine logCounting_le_of_le (fun z ↦ ?_) hr
  simp only [maskDivisor_apply, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    nsmul_eq_mul, Function.locallyFinsuppWithin.truncate₁,
    Function.locallyFinsuppWithin.truncate_apply]
  have hnn : 0 ≤ targetDivisor f a z := by
    simpa only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] using
      targetDivisor_nonneg f a z
  split_ifs <;> omega

theorem reducedCountingFnPred_le_reducedCountingFn (f : ℂ → ℂ) (a : WithTop ℂ)
    (P : ℕ → Prop) {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingFnPred f a P r ≤ reducedCountingFn f a r := by
  classical
  rw [reducedCountingFnPred_def, reducedCountingFn_eq_truncate]
  refine logCounting_le_of_le (fun z ↦ ?_) hr
  simp only [reducedFilterDivisor_apply, Function.locallyFinsuppWithin.truncate₁,
    Function.locallyFinsuppWithin.truncate_apply]
  have hnn : 0 ≤ targetDivisor f a z := by
    simpa only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] using
      targetDivisor_nonneg f a z
  split_ifs <;> omega

theorem countingFnPred_le_countingFn (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    {r : ℝ} (hr : 1 ≤ r) : countingFnPred f a P r ≤ countingFn f a r := by
  classical
  rw [countingFnPred_def, countingFn_eq_targetDivisor]
  refine logCounting_le_of_le (fun z ↦ ?_) hr
  simp only [filterDivisor_apply]
  have hnn : 0 ≤ targetDivisor f a z := by
    simpa only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] using
      targetDivisor_nonneg f a z
  split_ifs <;> omega

theorem diffMultCountingFn_le_reducedCountingFn (f g : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) : diffMultCountingFn f g a r ≤ reducedCountingFn f a r := by
  rw [diffMultCountingFn_def, reducedCountingFn_eq_truncate]
  refine logCounting_le_of_le (fun z ↦ ?_) hr
  simp only [diffMultDivisor_apply, Function.locallyFinsuppWithin.truncate₁,
    Function.locallyFinsuppWithin.truncate_apply]
  have hpos := valueMultiplicity_pos_iff f a z
  have hnn : 0 ≤ targetDivisor f a z := by
    simpa only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] using
      targetDivisor_nonneg f a z
  split_ifs with h1 <;> [have := hpos.mp h1.1; skip] <;> omega

end CountingFunctions

/-! ### Small Functions, Linear Difference Polynomials, and Remark 1.1 -/

section LinearDiffPoly

/-- `a : ℂ → ℂ` is a small function of `f : ℂ → ℂ` (`a ∈ S(f)`) if `a` is meromorphic on `ℂ`
and `characteristic a ⊤` is `IsSmallError f`. -/
def IsSmallFunction (f a : ℂ → ℂ) : Prop :=
  Meromorphic a ∧ IsSmallError f (fun r ↦ characteristic a ⊤ r)

/-- Definitional characterization of `IsSmallFunction`. -/
theorem isSmallFunction_def (f a : ℂ → ℂ) :
    IsSmallFunction f a ↔ Meromorphic a ∧ IsSmallError f (fun r ↦ characteristic a ⊤ r) := by
  unfold IsSmallFunction; rfl

/-- Every constant function is a small function of any transcendental meromorphic `f`. -/
theorem isSmallFunction_const {f : ℂ → ℂ} (hf : IsTranscendental f) (c : ℂ) :
    IsSmallFunction f (fun _ ↦ c) := by
  refine ⟨Meromorphic.const c, ?_⟩
  simpa only [characteristic_const] using IsSmallError.of_const hf (posLog ‖c‖)

/-- Evaluation of a linear difference polynomial
`L(z, f) = ∑ j : Fin (k + 1), b j z * f (z + c j)`. -/
def evalLinearDiffPoly {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) (c : Fin (k + 1) → ℂ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin (k + 1), b j z * f (z + c j)

/-- Definitional formula for `evalLinearDiffPoly`. -/
theorem evalLinearDiffPoly_def {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) (c : Fin (k + 1) → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    evalLinearDiffPoly b c f z = ∑ j : Fin (k + 1), b j z * f (z + c j) := by
  unfold evalLinearDiffPoly; rfl

@[simp]
theorem evalLinearDiffPoly_zero_order (b : Fin 1 → ℂ → ℂ) (c : Fin 1 → ℂ) (f : ℂ → ℂ)
    (z : ℂ) : evalLinearDiffPoly b c f z = b 0 z * f (z + c 0) := by
  simp [evalLinearDiffPoly_def]

theorem meromorphic_evalLinearDiffPoly {k : ℕ} {b : Fin (k + 1) → ℂ → ℂ}
    (hb : ∀ j, Meromorphic (b j)) (c : Fin (k + 1) → ℂ) {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (evalLinearDiffPoly b c f) := by
  have h_eq : evalLinearDiffPoly b c f = fun w ↦ ∑ j : Fin (k + 1), b j w * f (w + c j) :=
    funext (evalLinearDiffPoly_def b c f)
  rw [h_eq]
  intro z
  refine MeromorphicAt.fun_sum fun j _ ↦ ?_
  have hcomp : MeromorphicAt (fun w ↦ f (w + c j)) z :=
    MeromorphicAt.comp_analyticAt (g := fun w ↦ w + c j) (hf (z + c j))
      (analyticAt_id.fun_add analyticAt_const)
  exact (hb j z).fun_mul hcomp

/-- Coefficient admissibility for `(1.1a)`: every `b j` belongs to `S(f)` and the top
coefficient `b_k` does not vanish identically (`¬ (b_k =ᶠ[codiscrete ℂ] 0)`). -/
def IsLinearDiffCoeffs {k : ℕ} (f : ℂ → ℂ) (b : Fin (k + 1) → ℂ → ℂ) : Prop :=
  (∀ j, IsSmallFunction f (b j)) ∧ ¬ (b ⟨k, Nat.lt_succ_self k⟩ =ᶠ[codiscrete ℂ] 0)

/-- Definitional characterization of `IsLinearDiffCoeffs`. -/
theorem isLinearDiffCoeffs_def {k : ℕ} (f : ℂ → ℂ) (b : Fin (k + 1) → ℂ → ℂ) :
    IsLinearDiffCoeffs f b ↔
      (∀ j, IsSmallFunction f (b j)) ∧ ¬ (b ⟨k, Nat.lt_succ_self k⟩ =ᶠ[codiscrete ℂ] 0) := by
  unfold IsLinearDiffCoeffs; rfl

/-- Condition `(1.1b)`: `∑ j, b_j(z) ≡ 1`. -/
def SatisfiesSumOne {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) : Prop :=
  (fun z ↦ ∑ j : Fin (k + 1), b j z) =ᶠ[codiscrete ℂ] fun _ ↦ 1

/-- Definitional characterization of `SatisfiesSumOne`. -/
theorem satisfiesSumOne_def {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) :
    SatisfiesSumOne b ↔ (fun z ↦ ∑ j : Fin (k + 1), b j z) =ᶠ[codiscrete ℂ] fun _ ↦ 1 := by
  unfold SatisfiesSumOne; rfl

/-- Condition `(1.1c)`: `∑ j, b_j(z) ≡ 0`. -/
def SatisfiesSumZero {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) : Prop :=
  (fun z ↦ ∑ j : Fin (k + 1), b j z) =ᶠ[codiscrete ℂ] 0

/-- Definitional characterization of `SatisfiesSumZero`. -/
theorem satisfiesSumZero_def {k : ℕ} (b : Fin (k + 1) → ℂ → ℂ) :
    SatisfiesSumZero b ↔ (fun z ↦ ∑ j : Fin (k + 1), b j z) =ᶠ[codiscrete ℂ] 0 := by
  unfold SatisfiesSumZero; rfl

/-- **Remark 1.1** (`\label{r1.1}`, `main.tex:101-104`): taking `c_j = j • p` and
`b_j(z) = (-1)^(k - j) * choose k j` represents the `k`-th forward difference operator
`(Δ_[p])^[k] f` as a linear difference polynomial `evalLinearDiffPoly b c f`, with admissible
constant small-function coefficients when `f` is transcendental. -/
theorem remark_1_1 (p : ℂ) (k : ℕ) :
    let b : Fin (k + 1) → ℂ → ℂ := fun j _ ↦ (-1 : ℂ) ^ (k - j.val) * (k.choose j.val : ℂ)
    let c : Fin (k + 1) → ℂ := fun j ↦ (j.val : ℂ) * p
    (∀ f : ℂ → ℂ, (Δ_[p])^[k] f = evalLinearDiffPoly b c f) ∧
      (∀ f : ℂ → ℂ, IsTranscendental f → IsLinearDiffCoeffs f b) := by
  intro b c
  refine ⟨fun f ↦ funext fun z ↦ ?_, fun f hf ↦ ?_⟩
  · rw [fwdDiff_iter_eq_sum_shift p f k z, evalLinearDiffPoly_def, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    simp only [hj_lt, ↓reduceDIte, b, c, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rfl
  · refine ⟨fun j ↦ isSmallFunction_const hf _, fun h0 ↦ ?_⟩
    obtain ⟨z, hz⟩ := Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 (0 : ℂ))
    simp only [b, Pi.zero_apply, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one] at hz
    exact one_ne_zero hz

end LinearDiffPoly

/-! ### Uniqueness Polynomial, Auxiliary Rational Function `W`, and Mobius Helpers -/

section UniquenessPolynomial

/-- The Banerjee--Ahamed polynomial `P(z) = a z^n + b z^(2m) + c z^m + d`. -/
noncomputable def polyP (a b c d : ℂ) (n m : ℕ) : Polynomial ℂ :=
  Polynomial.C a * Polynomial.X ^ n + Polynomial.C b * Polynomial.X ^ (2 * m) +
    Polynomial.C c * Polynomial.X ^ m + Polynomial.C d

/-- Definitional formula for `polyP`. -/
theorem polyP_def (a b c d : ℂ) (n m : ℕ) :
    polyP a b c d n m = Polynomial.C a * Polynomial.X ^ n +
      Polynomial.C b * Polynomial.X ^ (2 * m) + Polynomial.C c * Polynomial.X ^ m +
      Polynomial.C d := by
  unfold polyP; rfl

@[simp]
theorem polyP_eval (a b c d : ℂ) (n m : ℕ) (z : ℂ) :
    (polyP a b c d n m).eval z = a * z ^ n + b * z ^ (2 * m) + c * z ^ m + d := by
  simp [polyP_def]

/-- Auxiliary rational function `W(z) = -a z^n / (b z^(2m) + c z^m + d)`. -/
noncomputable def ratW (a b c d : ℂ) (n m : ℕ) (z : ℂ) : ℂ :=
  -(a * z ^ n) / (b * z ^ (2 * m) + c * z ^ m + d)

/-- Definitional formula for `ratW`. -/
theorem ratW_def (a b c d : ℂ) (n m : ℕ) (z : ℂ) :
    ratW a b c d n m z = -(a * z ^ n) / (b * z ^ (2 * m) + c * z ^ m + d) := by
  unfold ratW; rfl

theorem ratW_sub_one_eq (a b c d : ℂ) (n m : ℕ) {z : ℂ}
    (hden : b * z ^ (2 * m) + c * z ^ m + d ≠ 0) :
    ratW a b c d n m z - 1 = -(polyP a b c d n m).eval z / (b * z ^ (2 * m) + c * z ^ m + d) := by
  rw [ratW_def, polyP_eval]
  field_simp [hden]
  ring

/-- The paper's literal `\gamma_j` expression at line 127 (omitting `\omega_j^{-n}`):
`-\frac{1}{n}(2 b m \omega^(2m) + c m \omega^m)`. -/
noncomputable def gammaVal (b c : ℂ) (n m : ℕ) (ω : ℂ) : ℂ :=
  -((2 * b * (m : ℂ) * ω ^ (2 * m) + c * (m : ℂ) * ω ^ m) / (n : ℂ))

/-- Definitional formula for `gammaVal`. -/
theorem gammaVal_def (b c : ℂ) (n m : ℕ) (ω : ℂ) :
    gammaVal b c n m ω = -((2 * b * (m : ℂ) * ω ^ (2 * m) + c * (m : ℂ) * ω ^ m) / (n : ℂ)) := by
  unfold gammaVal; rfl

/-- The corrected `\gamma_j` expression restoring the missing `\omega_j^{-n}` factor:
`-\frac{1}{n \omega^n}(2 b m \omega^(2m) + c m \omega^m)`. -/
noncomputable def gammaValCorrected (b c : ℂ) (n m : ℕ) (ω : ℂ) : ℂ :=
  -((2 * b * (m : ℂ) * ω ^ (2 * m) + c * (m : ℂ) * ω ^ m) / ((n : ℂ) * ω ^ n))

/-- Definitional formula for `gammaValCorrected`. -/
theorem gammaValCorrected_def (b c : ℂ) (n m : ℕ) (ω : ℂ) :
    gammaValCorrected b c n m ω =
      -((2 * b * (m : ℂ) * ω ^ (2 * m) + c * (m : ℂ) * ω ^ m) / ((n : ℂ) * ω ^ n)) := by
  unfold gammaValCorrected; rfl

/-- Predicate for `\omega` being a root of `z^m + \frac{2nd}{c(n - m)} = 0` (`main.tex:127`). -/
def IsOmegaRoot (c d : ℂ) (n m : ℕ) (ω : ℂ) : Prop :=
  ω ^ m + 2 * (n : ℂ) * d / (c * ((n : ℂ) - (m : ℂ))) = 0

/-- Definitional characterization of `IsOmegaRoot`. -/
theorem isOmegaRoot_def (c d : ℂ) (n m : ℕ) (ω : ℂ) :
    IsOmegaRoot c d n m ω ↔ ω ^ m + 2 * (n : ℂ) * d / (c * ((n : ℂ) - (m : ℂ))) = 0 := by
  unfold IsOmegaRoot; rfl

/-- The paper's literal `\beta_j = a / \gamma_j` (`\label{e1.1g}`, `main.tex:133`). -/
noncomputable def betaVal (a b c : ℂ) (n m : ℕ) (ω : ℂ) : ℂ :=
  a / gammaVal b c n m ω

/-- Definitional formula for `betaVal`. -/
theorem betaVal_def (a b c : ℂ) (n m : ℕ) (ω : ℂ) :
    betaVal a b c n m ω = a / gammaVal b c n m ω := by
  unfold betaVal; rfl

/-- The paper's literal standing parameter hypotheses from `(1.1)` (`main.tex:127`):
`m ≥ 1`, `n > 2m`, `gcd(n, m) = 1`, `a, b, c, d ≠ 0`, `c^2/(4bd) = n(n-2m)/(n-m)^2 ≠ 1`,
and `a ≠ gammaVal b c n m ω` for every root `ω` of `IsOmegaRoot c d n m ω`. -/
def IsPolyParams (a b c d : ℂ) (n m : ℕ) : Prop :=
  1 ≤ m ∧ 2 * m < n ∧ Nat.Coprime n m ∧
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    c ^ 2 / (4 * b * d) = (n : ℂ) * ((n : ℂ) - 2 * m) / ((n : ℂ) - m) ^ 2 ∧
    c ^ 2 / (4 * b * d) ≠ 1 ∧
    ∀ ω : ℂ, IsOmegaRoot c d n m ω → a ≠ gammaVal b c n m ω

/-- Repaired standing parameter hypotheses using `gammaValCorrected` (restoring `\omega_j^{-n}`). -/
def IsPolyParamsCorrected (a b c d : ℂ) (n m : ℕ) : Prop :=
  1 ≤ m ∧ 2 * m < n ∧ Nat.Coprime n m ∧
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    c ^ 2 / (4 * b * d) = (n : ℂ) * ((n : ℂ) - 2 * m) / ((n : ℂ) - m) ^ 2 ∧
    c ^ 2 / (4 * b * d) ≠ 1 ∧
    ∀ ω : ℂ, IsOmegaRoot c d n m ω → a ≠ gammaValCorrected b c n m ω

theorem isPolyParams_def (a b c d : ℂ) (n m : ℕ) :
    IsPolyParams a b c d n m ↔
      1 ≤ m ∧ 2 * m < n ∧ Nat.Coprime n m ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      c ^ 2 / (4 * b * d) = (n : ℂ) * ((n : ℂ) - 2 * m) / ((n : ℂ) - m) ^ 2 ∧
      c ^ 2 / (4 * b * d) ≠ 1 ∧
      ∀ ω : ℂ, IsOmegaRoot c d n m ω → a ≠ gammaVal b c n m ω := by
  unfold IsPolyParams; rfl

theorem isPolyParamsCorrected_def (a b c d : ℂ) (n m : ℕ) :
    IsPolyParamsCorrected a b c d n m ↔
      1 ≤ m ∧ 2 * m < n ∧ Nat.Coprime n m ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      c ^ 2 / (4 * b * d) = (n : ℂ) * ((n : ℂ) - 2 * m) / ((n : ℂ) - m) ^ 2 ∧
      c ^ 2 / (4 * b * d) ≠ 1 ∧
      ∀ ω : ℂ, IsOmegaRoot c d n m ω → a ≠ gammaValCorrected b c n m ω := by
  unfold IsPolyParamsCorrected; rfl

/-- Auxiliary difference of logarithmic derivatives `H` (`main.tex:170`):
`H(z) = (F''(z)/F'(z) - 2 F'(z)/(F(z) - 1)) - (G''(z)/G'(z) - 2 G'(z)/(G(z) - 1))`. -/
noncomputable def fnH (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
    (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1))

/-- Auxiliary difference `V` (`main.tex:170`):
`V(z) = F'(z)/(F(z)(F(z) - 1)) - G'(z)/(G(z)(G(z) - 1))`. -/
noncomputable def fnV (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv F z / (F z * (F z - 1)) - deriv G z / (G z * (G z - 1))

theorem fnH_def (F G : ℂ → ℂ) (z : ℂ) :
    fnH F G z =
      (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
        (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1)) := by
  unfold fnH; rfl

theorem fnV_def (F G : ℂ → ℂ) (z : ℂ) :
    fnV F G z = deriv F z / (F z * (F z - 1)) - deriv G z / (G z * (G z - 1)) := by
  unfold fnV; rfl

theorem meromorphic_fnH {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G) :
    Meromorphic (fnH F G) := by
  intro z
  exact (((hF.deriv.deriv z).div (hF.deriv z)).sub
      (((Meromorphic.const 2 z).mul (hF.deriv z)).div ((hF z).sub (Meromorphic.const 1 z)))).sub
    (((hG.deriv.deriv z).div (hG.deriv z)).sub
      (((Meromorphic.const 2 z).mul (hG.deriv z)).div ((hG z).sub (Meromorphic.const 1 z))))

theorem meromorphic_fnV {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G) :
    Meromorphic (fnV F G) := by
  intro z
  exact ((hF.deriv z).div ((hF z).mul ((hF z).sub (Meromorphic.const 1 z)))).sub
    ((hG.deriv z).div ((hG z).mul ((hG z).sub (Meromorphic.const 1 z))))

end UniquenessPolynomial

end Papers.arxiv_2009_12854
