module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Papers.arxiv_2012_14532.CurvatureEnergy
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# `H²` Unit-Speed Curve Density and `Γ`-Convergence as `ε → 0` (Lemma 2.6)

Constructive `H²` unit-speed approximation in `𝒞` (`ArcLengthCurve d`, `d ≥ 2`) and Lemma 2.6
(`\label{gamma}`) of `arXiv:2012.14532v1`, proving that the curvature-penalized functionals
`ℰ_μ^{λ,ε,p}` (`curvPenalizedEnergy`) `Γ`-converge to the unpenalized curve functional `E_μ^{λ,p}`
(`avgDistCurveEnergy`) in the orientation-invariant metric of `𝒞` as `ε → 0`.

## Main declarations

- `Papers.«arxiv-2012.14532».exists_memH2_tendsto_arcLengthCurve`: for `d ≥ 2`, every unit-speed
  curve `φ ∈ 𝒞` is approximated in `𝒞` by `H²` unit-speed curves `ψ_k` of equal length `L(ψ_k) =
  L(φ)` (used in Step 2 of Lemma 2.6).
- `Papers.«arxiv-2012.14532».hasGammaLiminf_curvPenalizedEnergy`: filter-indexed `Γ`-liminf lower
  bound along any family with eventually nonnegative `ε` (Step 1 of Lemma 2.6).
- `Papers.«arxiv-2012.14532».tendstoGammaFilter_curvPenalizedEnergy`: filter `Γ`-convergence along
  `𝓝[>] (0 : ℝ)` (`ε → 0⁺`).
- `Papers.«arxiv-2012.14532».tendstoGamma_curvPenalizedEnergy`: Lemma 2.6 (`\label{gamma}`),
  sequential `Γ`-convergence `ℰ_μ^{λ,ε_n,p} →_Γ E_μ^{λ,p}` as `ε_n → 0` (`ε_n ≥ 0`).
- `Papers.«arxiv-2012.14532».rightAngleCornerCurve`: explicit non-`H²` corner witness in `ℝ²`
  separating pointwise limits (`+∞`) from the finite `Γ`-limit `E_μ^{λ,p}`.
- `Papers.«arxiv-2012.14532».tentCurve1D` & `not_exists_memH2_tendsto_tentCurve1D`: sharpness of
  `d ≥ 2` via a folded unit-speed curve in `ℝ¹` at distance `≥ 1 / 2` from every `H²` curve.

## Source correspondence

- `curve-pen-arXiv.tex`, Lemma 2.6 (`\label{gamma}`, lines 1354–1410)

-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Private normalization, piecewise-linear interpolation, and line-avoidance helpers -/

private theorem abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (s t : ℝ) :
    |(projIcc a b hab s : ℝ) - (projIcc a b hab t : ℝ)| ≤ |s - t| := by
  simp only [coe_projIcc]
  exact (abs_max_sub_max_le_max a _ a _).trans
    (max_le (by simp) ((abs_min_sub_min_le_max b s b t).trans (max_le (by simp) le_rfl)))

private theorem clampedIcc_idem {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    (projIcc 0 L hL (projIcc 0 L hL t : ℝ) : ℝ) = (projIcc 0 L hL t : ℝ) :=
  congrArg Subtype.val (projIcc_of_mem hL (projIcc 0 L hL t).2)

private theorem dist_if_le_mul {E : Type*} [PseudoMetricSpace E]
    {K₁ K₂ : ℝ≥0} {f g : ℝ → E} (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g)
    {p : ℝ} (hp : f p = g p) (s t : ℝ) :
    dist (if s ≤ p then f s else g s) (if t ≤ p then f t else g t) ≤
      ((max K₁ K₂ : ℝ≥0) : ℝ) * dist s t := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t s (le_of_not_ge hst)
  set K : ℝ := ((max K₁ K₂ : ℝ≥0) : ℝ)
  have hK₁ : (K₁ : ℝ) ≤ K := NNReal.coe_le_coe.2 (le_max_left K₁ K₂)
  have hK₂ : (K₂ : ℝ) ≤ K := NNReal.coe_le_coe.2 (le_max_right K₁ K₂)
  by_cases htp : t ≤ p
  · simp only [hst.trans htp, htp, ↓reduceIte]
    exact (hf.dist_le_mul s t).trans (mul_le_mul_of_nonneg_right hK₁ dist_nonneg)
  · by_cases hsp : s ≤ p
    · have hpt : p < t := lt_of_not_ge htp
      simp only [hsp, htp, ↓reduceIte]
      have h1 : dist (f s) (f p) ≤ K * (p - s) := by
        simpa only [Real.dist_eq, abs_sub_comm s p, abs_of_nonneg (sub_nonneg.2 hsp)] using
          (hf.dist_le_mul s p).trans (mul_le_mul_of_nonneg_right hK₁ dist_nonneg)
      have h2 : dist (g p) (g t) ≤ K * (t - p) := by
        simpa only [Real.dist_eq, abs_sub_comm p t, abs_of_nonneg (sub_nonneg.2 hpt.le)] using
          (hg.dist_le_mul p t).trans (mul_le_mul_of_nonneg_right hK₂ dist_nonneg)
      have hst' : dist s t = t - s := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      calc dist (f s) (g t) ≤ dist (f s) (f p) + dist (g p) (g t) := by
            rw [← hp]; exact dist_triangle _ _ _
        _ ≤ K * (p - s) + K * (t - p) := add_le_add h1 h2
        _ = K * dist s t := by rw [hst']; ring
    · simp only [hsp, htp, ↓reduceIte]
      exact (hg.dist_le_mul s t).trans (mul_le_mul_of_nonneg_right hK₂ dist_nonneg)

private theorem norm_normalize_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖‖x‖⁻¹ • x - y‖ ≤ 2 * ‖x - y‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖‖x‖⁻¹ • x - x‖ = |1 - ‖x‖| := by
    rw [show ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, show |‖x‖⁻¹ - 1| * ‖x‖ = |‖x‖⁻¹ - 1| * |‖x‖| by rw [abs_of_pos hxpos],
      ← abs_mul, sub_mul, inv_mul_cancel₀ hxpos.ne', one_mul]
  calc ‖‖x‖⁻¹ • x - y‖ ≤ |1 - ‖x‖| + ‖x - y‖ := by
        rw [← h1]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := by rw [← hy, abs_sub_comm]; gcongr; exact abs_norm_sub_norm_le x y
    _ = 2 * ‖x - y‖ := by ring

private theorem norm_normalize_sub_normalize_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} {δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ ‖x‖) (hy : δ ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ (2 / δ) * ‖x - y‖ := by
  have hxpos : 0 < ‖x‖ := hδ.trans_le hx
  have hypos : 0 < ‖y‖ := hδ.trans_le hy
  have h1 : ‖‖y‖⁻¹ • x‖⁻¹ • (‖y‖⁻¹ • x) = ‖x‖⁻¹ • x := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hypos), smul_smul]
    congr 1; field_simp [hxpos.ne', hypos.ne']
  have h2 : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hypos), inv_mul_cancel₀ hypos.ne']
  calc ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖‖y‖⁻¹ • x - ‖y‖⁻¹ • y‖ := by
        rw [← h1]; exact norm_normalize_sub_unit_le
          (smul_ne_zero (inv_ne_zero hypos.ne') (norm_pos_iff.1 hxpos)) h2
    _ = 2 * ‖y‖⁻¹ * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hypos), mul_assoc]
    _ ≤ (2 / δ) * ‖x - y‖ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hypos hδ).2 hy) zero_le_two) (norm_nonneg _)

private noncomputable def segInterp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (c h t : ℝ) : E :=
  let s := (projIcc 0 1 zero_le_one ((t - c) / h) : ℝ)
  (1 - s) • a + s • b

private theorem lipschitzWith_segInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (c : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ K : ℝ≥0, LipschitzWith K (segInterp a b c h) := by
  refine ⟨Real.toNNReal (‖b - a‖ / h), lipschitzWith_iff_dist_le_mul.2 fun s t ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
  let r₁ := (projIcc 0 1 zero_le_one ((s - c) / h) : ℝ)
  let r₂ := (projIcc 0 1 zero_le_one ((t - c) / h) : ℝ)
  have hdiff : segInterp a b c h s - segInterp a b c h t = (r₁ - r₂) • (b - a) := by
    change ((1 - r₁) • a + r₁ • b) - ((1 - r₂) • a + r₂ • b) = _; module
  have hr : |r₁ - r₂| ≤ |s - t| / h := (abs_projIcc_sub_le zero_le_one _ _).trans_eq (by
    rw [show (s - c) / h - (t - c) / h = (s - t) / h by ring, abs_div, abs_of_pos hh])
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq (by ring)

private noncomputable def pwLin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℕ → E) (h : ℝ) : ℕ → ℝ → E
  | 0 => segInterp (v 0) (v 1) 0 h
  | k + 1 => fun t ↦ if t ≤ ((k + 1 : ℕ) : ℝ) * h then pwLin v h k t
      else segInterp (v (k + 1)) (v (k + 2)) (((k + 1 : ℕ) : ℝ) * h) h t

private theorem pwLin_eq_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℕ → E) {h : ℝ} (hh : 0 < h) :
    ∀ k t, ((k + 1 : ℕ) : ℝ) * h ≤ t → pwLin v h k t = v (k + 1) := by
  intro k; induction k with
  | zero =>
    intro t ht; simp only [pwLin, segInterp]
    rw [projIcc_of_right_le zero_le_one ((one_le_div hh).2 (by simpa using ht))]; simp
  | succ k _ =>
    intro t ht
    have hnot : ¬ t ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast at ht ⊢; linarith
    simp only [pwLin, hnot, ↓reduceIte, segInterp]
    rw [projIcc_of_right_le zero_le_one ((one_le_div hh).2 (by push_cast at ht ⊢; linarith))]
    simp

private theorem exists_lipschitzWith_pwLin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) {h : ℝ} (hh : 0 < h) :
    ∀ k, ∃ K : ℝ≥0, LipschitzWith K (pwLin v h k) := by
  intro k; induction k with
  | zero => exact lipschitzWith_segInterp (v 0) (v 1) 0 hh
  | succ k ih =>
    obtain ⟨K₁, hK₁⟩ := ih
    obtain ⟨K₂, hK₂⟩ := lipschitzWith_segInterp (v (k + 1)) (v (k + 2)) (((k + 1 : ℕ) : ℝ) * h) hh
    have hmatch : pwLin v h k (((k + 1 : ℕ) : ℝ) * h) =
        segInterp (v (k + 1)) (v (k + 2)) (((k + 1 : ℕ) : ℝ) * h) h (((k + 1 : ℕ) : ℝ) * h) := by
      rw [pwLin_eq_right v hh k _ le_rfl]; simp [segInterp]
    exact ⟨max K₁ K₂, lipschitzWith_iff_dist_le_mul.2 fun s t ↦ dist_if_le_mul hK₁ hK₂ hmatch s t⟩

private theorem pwLin_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℕ → E) {h : ℝ} (hh : 0 < h) :
    ∀ k {t : ℝ}, t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * h) →
      ∃ (j : Fin (k + 1)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
        pwLin v h k t = (1 - s) • v j + s • v (j + 1) ∧
        |t - (j : ℝ) * h| ≤ h ∧ |t - ((j + 1 : ℕ) : ℝ) * h| ≤ h := by
  intro k; induction k with
  | zero =>
    intro t ht
    refine ⟨⟨0, Nat.succ_pos 0⟩, (projIcc 0 1 zero_le_one ((t - 0) / h) : ℝ),
      (projIcc 0 1 zero_le_one _).2, rfl, ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg ht.1]; simpa using ht.2
    · rw [abs_le]; push_cast at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  | succ k ih =>
    intro t ht; simp only [pwLin]; split_ifs with hle
    · obtain ⟨j, s, hs, heq, h1, h2⟩ := ih ⟨ht.1, hle⟩
      exact ⟨j.castSucc, s, hs, heq, h1, h2⟩
    · have hgt : ((k + 1 : ℕ) : ℝ) * h < t := lt_of_not_ge hle
      refine ⟨Fin.last (k + 1), (projIcc 0 1 zero_le_one ((t - ((k + 1 : ℕ) : ℝ) * h) / h) : ℝ),
        (projIcc 0 1 zero_le_one _).2, rfl, ?_, ?_⟩ <;>
      · simp only [Fin.val_last, abs_le]; push_cast at hgt ht ⊢; constructor <;> linarith [ht.2]

private theorem exists_small_vec_not_mem_lines {d : ℕ} (hd : 2 ≤ d)
    {n : ℕ} (a b : Fin n → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ r ∧
      ∀ j : Fin n, ∀ s : ℝ, (1 - s) • a j + s • b j ≠ v := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
  let ρ : ℝ := min (r / 2) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (by norm_num)
  let M : ℕ := 2 * n + 1
  let c : Fin M → ℝ := fun m ↦ ((m : ℕ) + 1 : ℝ) * ρ / (M : ℝ)
  let γ : Fin M → EuclideanSpace ℝ (Fin d) := fun m ↦ c m • e₀ + (c m ^ 2) • e₁
  have hc_inj : Function.Injective c := fun m₁ m₂ h ↦ by
    have hM : (M : ℝ) ≠ 0 := by positivity
    have h1 := mul_right_cancel₀ (div_ne_zero hρ_pos.ne' hM)
      (by simpa only [c, mul_div_assoc] using h)
    exact Fin.ext (by exact_mod_cast add_right_cancel h1)
  let bad : Fin n → Finset (Fin M) := fun j ↦
    Finset.univ.filter fun m ↦ ∃ s : ℝ, (1 - s) • a j + s • b j = γ m
  have hcard : ∀ j : Fin n, (bad j).card ≤ 2 := fun j ↦ by
    by_contra hgt
    obtain ⟨m₁, hm₁⟩ := Finset.card_pos.1 (by omega : 0 < (bad j).card)
    have hc₁ := Finset.card_erase_of_mem hm₁
    obtain ⟨m₂, hm₂⟩ := Finset.card_pos.1 (by omega : 0 < ((bad j).erase m₁).card)
    have hc₂ := Finset.card_erase_of_mem hm₂
    obtain ⟨m₃, hm₃⟩ := Finset.card_pos.1 (by omega : 0 < (((bad j).erase m₁).erase m₂).card)
    have hcoord : ∀ m ∈ bad j, ∃ s : ℝ,
        c m = (1 - s) * a j i₀ + s * b j i₀ ∧ c m ^ 2 = (1 - s) * a j i₁ + s * b j i₁ :=
      fun m hm ↦ let ⟨s, hs⟩ := (Finset.mem_filter.1 hm).2
        ⟨s, by simpa [γ, e₀, e₁, i₀, i₁, Pi.single_apply] using
          (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hs).symm,
          by simpa [γ, e₀, e₁, i₀, i₁, Pi.single_apply] using
            (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) hs).symm⟩
    obtain ⟨s₁, hx₁, hy₁⟩ := hcoord m₁ hm₁
    obtain ⟨s₂, hx₂, hy₂⟩ := hcoord m₂ (Finset.mem_erase.1 hm₂).2
    obtain ⟨s₃, hx₃, hy₃⟩ := hcoord m₃ (Finset.mem_erase.1 (Finset.mem_erase.1 hm₃).2).2
    have hdet0 : (c m₂ - c m₁) * (c m₃ - c m₁) * (c m₃ - c m₂) = 0 := by
      calc (c m₂ - c m₁) * (c m₃ - c m₁) * (c m₃ - c m₂)
          = (c m₂ - c m₁) * (c m₃ ^ 2 - c m₁ ^ 2) -
              (c m₂ ^ 2 - c m₁ ^ 2) * (c m₃ - c m₁) := by ring
        _ = 0 := by rw [hy₁, hy₂, hy₃, hx₁, hx₂, hx₃]; ring
    exact mul_ne_zero
      (mul_ne_zero (sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hm₂).1 (hc_inj h))
        (sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hm₃).2).1 (hc_inj h)))
      (sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hm₃).1 (hc_inj h)) hdet0
  have hex : ∃ m : Fin M, m ∉ Finset.univ.biUnion bad := by
    by_contra hall; push Not at hall
    have hle := (Finset.card_le_card (fun m _ ↦ hall m : Finset.univ ⊆ _)).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ hcard j))
    simp [M] at hle; omega
  obtain ⟨m, hm⟩ := hex
  refine ⟨γ m, ?_, fun j s hEq ↦ hm (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
    Finset.mem_filter.2 ⟨Finset.mem_univ m, s, hEq⟩⟩)⟩
  have hcm_le : c m ≤ ρ := (div_le_iff₀ (by positivity : (0 : ℝ) < M)).2 (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (show ((m : ℕ) + 1 : ℝ) ≤ (M : ℝ) from by exact_mod_cast Nat.succ_le_of_lt m.2) hρ_pos.le)
  have hcm_nn : 0 ≤ c m := by positivity
  calc ‖γ m‖ ≤ ‖c m • e₀‖ + ‖(c m ^ 2) • e₁‖ := norm_add_le _ _
    _ = c m + c m ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcm_nn,
        abs_of_nonneg (sq_nonneg _), horth.1 i₀, horth.1 i₁, mul_one, mul_one]
    _ ≤ r := by nlinarith [min_le_left (r / 2) (1 / 2), min_le_right (r / 2) (1 / 2)]

/-! ### Constructing `H²` unit-speed curves from Lipschitz sphere-valued velocities -/

private theorem hasDerivAt_clampedIntegral {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw_cont : Continuous w) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun r : ℝ ↦ x₀ + ∫ s in (0 : ℝ)..(projIcc 0 L hL.le r : ℝ), w s) (w t) t := by
  have heq : (fun r : ℝ ↦ x₀ + ∫ s in (0 : ℝ)..(projIcc 0 L hL.le r : ℝ), w s) =ᶠ[𝓝 t]
      fun r : ℝ ↦ x₀ + ∫ s in (0 : ℝ)..r, w s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hr)]
  exact ((intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 t)
    (hw_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hw_cont.continuousAt).const_add
    x₀).congr_of_eventuallyEq heq

private noncomputable def curveOfLipschitzUnitVel {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw_lip : ∃ K : ℝ≥0, LipschitzWith K w)
    (hw_unit : ∀ t : ℝ, ‖w t‖ = 1) : ArcLengthCurve d where
  domainLen := L
  domainLen_nonneg := hL.le
  toFun := fun t ↦ x₀ + ∫ s in (0 : ℝ)..(projIcc 0 L hL.le t : ℝ), w s
  eq_projIcc := fun t ↦ by rw [clampedIcc_idem hL.le t]
  lipschitzOn := by
    obtain ⟨Kw, hKw⟩ := hw_lip
    refine ⟨1, fun s hs t ht ↦ ?_⟩
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    apply ENNReal.ofReal_le_ofReal
    simp only [projIcc_of_mem hL.le hs, projIcc_of_mem hL.le ht, dist_eq_norm]
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
      (hKw.continuous.intervalIntegrable 0 t) (hKw.continuous.intervalIntegrable t s),
      add_sub_cancel_left]
    simpa only [one_mul, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun r _ ↦ (hw_unit r).le
  unit_speed := by
    obtain ⟨Kw, hKw⟩ := hw_lip
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ by
      rw [(hasDerivAt_clampedIntegral x₀ hL hKw.continuous ht).deriv, hw_unit t]

private theorem curveOfLipschitzUnitVel_props {d : ℕ}
    (φ : ArcLengthCurve d) (hL : 0 < φ.length)
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw_lip : ∃ K : ℝ≥0, LipschitzWith K w)
    (hw_unit : ∀ t : ℝ, ‖w t‖ = 1) :
    let ψ := curveOfLipschitzUnitVel (φ 0) hL hw_lip hw_unit
    ψ.length = φ.length ∧
      ψ.MemH2 ∧
      dist ψ φ ≤ ∫ t in Ioo 0 φ.length, ‖w t - deriv φ t‖ := by
  set L := φ.length
  set ψ := curveOfLipschitzUnitVel (φ 0) hL hw_lip hw_unit
  have hlen : ψ.length = L := ψ.length_eq_domainLen
  obtain ⟨Kw, hKw⟩ := hw_lip
  have hψ_deriv : ∀ t ∈ Ioo 0 L, HasDerivAt ψ (w t) t := fun t ht ↦
    hasDerivAt_clampedIntegral (φ 0) hL hKw.continuous ht
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hH2 : ψ.MemH2 := by
    rw [ArcLengthCurve.memH2_def]
    intro _ i
    rw [hlen]
    let ui : ℝ → ℝ := fun t ↦ ψ t i
    let wi : ℝ → ℝ := fun t ↦ w t i
    have hui_lip : LipschitzWith 1 ui := lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
      exact (PiLp.norm_apply_le (ψ s - ψ t) i).trans (ψ.norm_apply_sub_le t s)
    have hwi_lip : LipschitzWith Kw wi := lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
      rw [dist_eq_norm, Real.dist_eq]
      exact (PiLp.norm_apply_le (w s - w t) i).trans
        (by simpa [dist_eq_norm, Real.dist_eq] using hKw.dist_le_mul s t)
    have hu : MemLp ui 2 (volume.restrict (Ioo 0 L)) := by
      refine MemLp.of_bound hui_lip.continuous.aestronglyMeasurable (‖ψ 0‖ + L) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1 : ‖ui t‖ ≤ ‖ψ t‖ := PiLp.norm_apply_le (ψ t) i
      have h2 : ‖ψ t‖ ≤ ‖ψ 0‖ + ‖ψ t - ψ 0‖ := by simpa using norm_add_le (ψ 0) (ψ t - ψ 0)
      have h3 : ‖ψ t - ψ 0‖ ≤ L := (ψ.norm_apply_sub_le 0 t).trans
        (by rw [sub_zero, abs_of_pos ht.1]; exact ht.2.le)
      linarith
    have hu' : MemLp wi 2 (volume.restrict (Ioo 0 L)) :=
      MemLp.of_bound hwi_lip.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ (PiLp.norm_apply_le (w t) i).trans_eq (hw_unit t))
    have hu'' : MemLp (deriv wi) 2 (volume.restrict (Ioo 0 L)) :=
      MemLp.of_bound (aestronglyMeasurable_deriv wi _) (Kw : ℝ)
        (Eventually.of_forall fun t ↦ norm_deriv_le_of_lipschitz hwi_lip)
    have hd₁ : HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩ ui wi 1 := by
      refine (hui_lip.lipschitzOnWith (s := uIcc 0 L)).absolutelyContinuousOnInterval
        |>.hasWeakLineDerivOn.congr_ae_deriv ?_
      change ∀ᵐ t ∂(volume.restrict (Ioo 0 L)), deriv ui t = wi t
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ by
        simpa [ui, wi, Function.comp_def] using
          ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hψ_deriv t ht)).deriv
    have hd₂ : HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩ wi (deriv wi) 1 :=
      (hwi_lip.lipschitzOnWith (s := uIcc 0 L)).absolutelyContinuousOnInterval.hasWeakLineDerivOn
    obtain ⟨u, hu_val, _, _⟩ := Wkp.exists_two_of_hasWeakLineDerivOn hu hu' hu'' hd₁ hd₂
    exact ⟨u, hu_val⟩
  have hdist : dist ψ φ ≤ ∫ t in Ioo 0 L, ‖w t - deriv φ t‖ := by
    rw [ArcLengthCurve.dist_eq, hlen, sub_self, abs_zero, add_zero]
    refine (min_le_left _ _).trans ?_
    rw [ContinuousMap.norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _)]
    intro s
    simp only [ContinuousMap.sub_apply, ArcLengthCurve.toConstSpeedMap_apply, hlen]
    have hψ0 : ψ 0 = φ 0 := by
      change φ 0 + ∫ r in (0 : ℝ)..(projIcc 0 L hL.le 0 : ℝ), w r = φ 0
      rw [projIcc_of_le_left hL.le le_rfl, intervalIntegral.integral_same, add_zero]
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 L := by
      rw [show L = ψ.domainLen from rfl]; exact ψ.absolutelyContinuousOnInterval
    have hφ_ac : AbsolutelyContinuousOnInterval φ 0 L := by
      rw [show L = φ.domainLen from φ.length_eq_domainLen]; exact φ.absolutelyContinuousOnInterval
    have hle := hψ_ac.norm_sub_le_integral_norm_deriv_sub hφ_ac hψ0
      ⟨mul_nonneg s.2.1 hL.le, by nlinarith [s.2.2]⟩
    rw [intervalIntegral.integral_of_le hL.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hle
    exact hle.trans_eq (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [(hψ_deriv t ht).deriv])
  exact ⟨hlen, hH2, hdist⟩

/-! ### `H²` unit-speed density in `𝒞` (`d ≥ 2`) -/

/-- For `d ≥ 2`, every unit-speed curve `φ ∈ 𝒞` is approximated in the metric of `𝒞` by a
sequence of `H²` unit-speed curves `ψ_k ∈ H²([0, L(φ)]; ℝ^d) ∩ 𝒞` of equal length `L(ψ_k) = L(φ)`.
This provides the constructive smooth approximation needed in Step 2 of Lemma 2.6. -/
theorem exists_memH2_tendsto_arcLengthCurve {d : ℕ} (hd : 2 ≤ d) (φ : ArcLengthCurve d) :
    ∃ ψs : ℕ → ArcLengthCurve d,
      (∀ k, (ψs k).MemH2) ∧
      (∀ k, (ψs k).length = φ.length) ∧
      Tendsto ψs atTop (𝓝 φ) := by
  rcases eq_or_lt_of_le φ.length_nonneg with h0 | hL
  · exact ⟨fun _ ↦ φ, fun _ ↦ by rw [ArcLengthCurve.memH2_def]; intro hpos; linarith,
      fun _ ↦ rfl, tendsto_const_nhds⟩
  · set L := φ.length
    have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hφ_int : IntegrableOn (deriv φ) (Ioo 0 L) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).1 (by
        rw [show L = φ.domainLen from φ.length_eq_domainLen]
        exact φ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional)
    have happrox : ∀ ε > 0, ∃ ψ : ArcLengthCurve d,
        ψ.MemH2 ∧ ψ.length = L ∧ dist ψ φ < ε := by
      intro ε hε
      let f : ℝ → EuclideanSpace ℝ (Fin d) := (Ioo 0 L).indicator (deriv φ)
      have hf_lp : MemLp f 1 volume :=
        memLp_one_iff_integrable.2 ((integrable_indicator_iff measurableSet_Ioo).2 hφ_int)
      obtain ⟨g, _, hfg, hg_cont, _⟩ := hf_lp.exists_hasCompactSupport_eLpNorm_sub_le
        ENNReal.one_ne_top (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ε / 10)).ne'
      have hg_int : IntegrableOn g (Ioo 0 L) volume :=
        hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hg_err : ∫ t in Ioo 0 L, ‖g t - deriv φ t‖ ≤ ε / 10 := by
        change ∫ t in Ioo 0 L, ‖(g - deriv φ) t‖ ≤ ε / 10
        rw [integral_norm_eq_lintegral_eNorm (hg_int.sub hφ_int).aestronglyMeasurable]
        have h1 : ∫⁻ t in Ioo 0 L, ‖(g - deriv φ) t‖ₑ = ∫⁻ t in Ioo 0 L, ‖(f - g) t‖ₑ :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            simp only [Pi.sub_apply, f, indicator_of_mem ht, ← ofReal_norm, norm_sub_rev]
        have h2 : ∫⁻ t in Ioo 0 L, ‖(f - g) t‖ₑ ≤ ENNReal.ofReal (ε / 10) := by
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rwa [← eLpNorm_one_eq_lintegral_eNorm
            (hf_lp.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable)]
        rw [h1]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      let η : ℝ := ε / (10 * L)
      have hη_pos : 0 < η := by positivity
      obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.1
        (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn) η hη_pos
      let N : ℕ := Nat.floor (L / r)
      let h : ℝ := L / (N + 1 : ℝ)
      have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have hh : 0 < h := by positivity
      have h_lt_r : h < r := (div_lt_iff₀ hN1).2 (by
        rw [mul_comm]; exact (div_lt_iff₀ hr_pos).1 (Nat.lt_floor_add_one (L / r)))
      have hNL : ((N + 1 : ℕ) : ℝ) * h = L := by push_cast; exact mul_div_cancel₀ L hN1.ne'
      let vg : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ g ((j : ℝ) * h)
      obtain ⟨Kp, hKp⟩ := exists_lipschitzWith_pwLin vg hh N
      obtain ⟨v₀, hv₀_norm, hv₀_avoid⟩ := exists_small_vec_not_mem_lines hd
        (fun j : Fin (N + 1) ↦ vg j) (fun j : Fin (N + 1) ↦ vg (j + 1)) hη_pos
      let q : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ pwLin vg h N (projIcc 0 L hL.le t) - v₀
      have hq_lip : LipschitzWith Kp q := lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
        have h1 := hKp.dist_le_mul (projIcc 0 L hL.le s : ℝ) (projIcc 0 L hL.le t : ℝ)
        simpa only [q, dist_sub_right, Real.dist_eq] using h1.trans
          (mul_le_mul_of_nonneg_left (abs_projIcc_sub_le hL.le s t) Kp.coe_nonneg)
      have hq_ne : ∀ t ∈ Icc 0 L, q t ≠ 0 := fun t ht ↦ by
        obtain ⟨j, s, _, heq, _, _⟩ := pwLin_mem_segment vg hh N (by rwa [hNL])
        have hqt : q t = (1 - s) • vg j + s • vg (j + 1) - v₀ := by
          simp only [q, projIcc_of_mem hL.le ht, heq]
        rw [hqt]; exact sub_ne_zero.2 (hv₀_avoid j s)
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hL.le) hq_lip.continuous.norm.continuousOn
      set δ := ‖q t₀‖
      have hδ : 0 < δ := norm_pos_iff.2 (hq_ne t₀ ht₀_mem)
      have hq_ge : ∀ t : ℝ, δ ≤ ‖q t‖ := fun t ↦ by
        have h1 : δ ≤ ‖q (projIcc 0 L hL.le t)‖ := ht₀_min (projIcc 0 L hL.le t).2
        rwa [show q (projIcc 0 L hL.le t) = q t by simp only [q, clampedIcc_idem hL.le t]] at h1
      let w : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ‖q t‖⁻¹ • q t
      have hw_unit : ∀ t : ℝ, ‖w t‖ = 1 := fun t ↦ by
        have hpos : 0 < ‖q t‖ := hδ.trans_le (hq_ge t)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
      have hw_lip : ∃ Kw : ℝ≥0, LipschitzWith Kw w :=
        ⟨Real.toNNReal (2 / δ) * Kp, lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), dist_eq_norm, mul_assoc]
          exact (norm_normalize_sub_normalize_le hδ (hq_ge s) (hq_ge t)).trans
            (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hq_lip.dist_le_mul s t)
              (by positivity))⟩
      obtain ⟨Kw, hKw⟩ := hw_lip
      have hw_int : IntegrableOn (fun t ↦ ‖w t - deriv φ t‖) (Ioo 0 L) volume :=
        ((MemLp.of_bound hKw.continuous.aestronglyMeasurable 1
          (Eventually.of_forall fun t ↦ (hw_unit t).le)).integrable one_le_two |>.sub hφ_int).norm
      have hae_unit : ∀ᵐ t ∂(volume.restrict (Ioo 0 L)), ‖deriv φ t‖ = 1 := by
        have h1 := φ.unit_speed; rwa [← φ.length_eq_domainLen] at h1
      have hw_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 L)),
          ‖w t - deriv φ t‖ ≤ 4 * η + 2 * ‖g t - deriv φ t‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_unit] with t ht ht1
        have htIcc : t ∈ Icc 0 L := Ioo_subset_Icc_self ht
        obtain ⟨j, s, hs, heq, hd1, hd2⟩ := pwLin_mem_segment vg hh N (by rwa [hNL])
        have hg1 : ‖vg j - g t‖ < η := by
          have hj1 : (j : ℝ) * h ∈ Icc 0 L := ⟨by positivity, by
            rw [← hNL]; push_cast
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.2.le) hh.le⟩
          simpa [vg, dist_eq_norm, Real.dist_eq, abs_sub_comm] using
            hr _ hj1 _ htIcc (by rw [Real.dist_eq, abs_sub_comm]; exact hd1.trans_lt h_lt_r)
        have hg2 : ‖vg (j + 1) - g t‖ < η := by
          have hj2 : ((j + 1 : ℕ) : ℝ) * h ∈ Icc 0 L := ⟨by positivity, by
            rw [← hNL]; push_cast
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.2) hh.le⟩
          simpa [vg, dist_eq_norm, Real.dist_eq, abs_sub_comm] using
            hr _ hj2 _ htIcc (by rw [Real.dist_eq, abs_sub_comm]; exact hd2.trans_lt h_lt_r)
        have hp_sub : ‖pwLin vg h N t - g t‖ ≤ η := by
          rw [heq, show (1 - s) • vg j + s • vg (j + 1) - g t =
              (1 - s) • (vg j - g t) + s • (vg (j + 1) - g t) by module]
          calc ‖(1 - s) • (vg j - g t) + s • (vg (j + 1) - g t)‖
              ≤ (1 - s) * ‖vg j - g t‖ + s * ‖vg (j + 1) - g t‖ := (norm_add_le _ _).trans_eq (by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1])
            _ ≤ η := by nlinarith [hs.1, hs.2]
        have hq_sub : ‖q t - deriv φ t‖ ≤ 2 * η + ‖g t - deriv φ t‖ := by
          rw [show q t - deriv φ t = (pwLin vg h N t - g t) - v₀ + (g t - deriv φ t) by
            simp only [q, projIcc_of_mem hL.le htIcc]; abel]
          linarith [norm_add_le ((pwLin vg h N t - g t) - v₀) (g t - deriv φ t),
            norm_sub_le (pwLin vg h N t - g t) v₀]
        linarith [norm_normalize_sub_unit_le (hq_ne t htIcc) ht1]
      have hw_err : ∫ t in Ioo 0 L, ‖w t - deriv φ t‖ < ε := by
        have h2g : IntegrableOn (fun t ↦ 2 * ‖g t - deriv φ t‖) (Ioo 0 L) volume :=
          (hg_int.sub hφ_int).norm.const_mul 2
        have hmono := integral_mono_ae hw_int ((integrable_const (4 * η)).add h2g) hw_ae
        simp only [Pi.add_apply] at hmono
        rw [integral_add (integrable_const (4 * η)) h2g, integral_const, integral_const_mul,
          measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hL.le, smul_eq_mul] at hmono
        have hLη : L * (4 * η) = 4 * ε / 10 := by dsimp only [η]; field_simp
        linarith
      obtain ⟨hlen, hH2, hdist⟩ := curveOfLipschitzUnitVel_props φ hL ⟨Kw, hKw⟩ hw_unit
      exact ⟨curveOfLipschitzUnitVel (φ 0) hL ⟨Kw, hKw⟩ hw_unit, hH2, hlen, hdist.trans_lt hw_err⟩
    let ψs : ℕ → ArcLengthCurve d := fun k ↦ (happrox (1 / (k + 1 : ℝ)) (by positivity)).choose
    have hψs : ∀ k, (ψs k).MemH2 ∧ (ψs k).length = L ∧ dist (ψs k) φ < 1 / (k + 1 : ℝ) :=
      fun k ↦ (happrox (1 / (k + 1 : ℝ)) (by positivity)).choose_spec
    refine ⟨ψs, fun k ↦ (hψs k).1, fun k ↦ (hψs k).2.1, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun k hk ↦ (hψs k).2.2.trans_le ((one_div_le_one_div (by positivity)
      (by positivity)).2 (by exact_mod_cast Nat.add_le_add_right hk 1)) |>.trans hN⟩

/-! ### `Γ`-convergence of `ℰ_μ^{λ,ε,p}` to `E_μ^{λ,p}` as `ε → 0` (Lemma 2.6) -/

/-- Filter-indexed `Γ`-liminf lower bound `G x ≤ liminf (fun i ↦ F i (u i)) l` along every
convergent net `u → x`. -/
def HasGammaLiminf {X ι : Type*} [TopologicalSpace X] (l : Filter ι)
    (F : ι → X → EReal) (G : X → EReal) : Prop :=
  ∀ x : X, ∀ u : ι → X, Tendsto u l (𝓝 x) → G x ≤ liminf (fun i ↦ F i (u i)) l

/-- Filter-indexed `Γ`-convergence along a filter `l`. -/
def TendstoGammaFilter {X ι : Type*} [TopologicalSpace X] (l : Filter ι)
    (F : ι → X → EReal) (G : X → EReal) : Prop :=
  HasGammaLiminf l F G ∧
    ∀ x : X, ∃ u : ι → X, Tendsto u l (𝓝 x) ∧ limsup (fun i ↦ F i (u i)) l ≤ G x

/-- Step 1 of Lemma 2.6 (`\label{gamma}`): filter-indexed `Γ`-liminf lower bound
`E_μ^{λ,p}(φ) ≤ liminf ℰ_μ^{λ,ε_i,p}(φ_i)` whenever `ε_i ≥ 0` eventually along `l`. -/
theorem hasGammaLiminf_curvPenalizedEnergy {d : ℕ} {ι : Type*} {l : Filter ι}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {ε : ι → ℝ} (hε : ∀ᶠ i in l, 0 ≤ ε i) :
    HasGammaLiminf l (fun i ↦ curvPenalizedEnergy μ lam (ε i) p)
      (fun φ ↦ ((avgDistCurveEnergy μ lam p φ : ℝ) : EReal)) := by
  intro φ u hu
  have hcont : Tendsto (fun i ↦ ((avgDistCurveEnergy μ lam p (u i) : ℝ) : EReal)) l
      (𝓝 ((avgDistCurveEnergy μ lam p φ : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.2
      (continuous_avgDistCurveEnergy hsupp lam hp)).continuousAt.tendsto.comp hu
  rw [le_liminf_iff]
  intro b hb
  filter_upwards [hcont.eventually (Ioi_mem_nhds hb), hε] with i hi hεi
  exact hi.trans_le (coe_avgDistCurveEnergy_le_curvPenalizedEnergy μ lam hεi p (u i))

private noncomputable def recoveryBound {d : ℕ} (ψs : ℕ → ArcLengthCurve d) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((ψs j).curvatureSqIntegral + 1)

private theorem recoveryBound_props {d : ℕ} (ψs : ℕ → ArcLengthCurve d) (k : ℕ) :
    (k + 1 : ℝ) ≤ recoveryBound ψs k ∧
      (ψs k).curvatureSqIntegral ≤ recoveryBound ψs k ∧
      0 < recoveryBound ψs k := by
  have h1 : (k + 1 : ℝ) ≤ recoveryBound ψs k :=
    (show (k + 1 : ℝ) = ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) by simp).trans_le
      (Finset.sum_le_sum fun j _ ↦ by linarith [(ψs j).curvatureSqIntegral_nonneg])
  have h2 : (ψs k).curvatureSqIntegral ≤ recoveryBound ψs k := by
    unfold recoveryBound
    exact (le_add_of_nonneg_right zero_le_one).trans
      (Finset.single_le_sum (f := fun j ↦ (ψs j).curvatureSqIntegral + 1)
        (fun j _ ↦ by linarith [(ψs j).curvatureSqIntegral_nonneg])
        (Finset.mem_range.2 (Nat.lt_succ_self k)))
  exact ⟨h1, h2, by linarith⟩

private noncomputable def recoveryIdx {d : ℕ} (ψs : ℕ → ArcLengthCurve d) (R : ℝ) : ℕ :=
  ((Finset.range (Nat.floor R + 1)).filter (fun k ↦ recoveryBound ψs k ≤ R)).sup id

private theorem recoveryIdx_ge {d : ℕ} (ψs : ℕ → ArcLengthCurve d) {R : ℝ} {K : ℕ}
    (hK : recoveryBound ψs K ≤ R) : K ≤ recoveryIdx ψs R :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2
    (Nat.lt_succ_of_le (Nat.le_floor (by linarith [(recoveryBound_props ψs K).1]))), hK⟩)

private theorem recovery_mul_curv_le_sqrt {d : ℕ} (ψs : ℕ → ArcLengthCurve d) {eps : ℝ}
    (heps : 0 < eps) (hlt : Real.sqrt eps < (recoveryBound ψs 0)⁻¹) :
    eps * (ψs (recoveryIdx ψs (Real.sqrt eps)⁻¹)).curvatureSqIntegral ≤ Real.sqrt eps := by
  set R := (Real.sqrt eps)⁻¹
  have h0 : recoveryBound ψs 0 ≤ R :=
    (le_inv_comm₀ (recoveryBound_props ψs 0).2.2 (Real.sqrt_pos.2 heps)).2 hlt.le
  let S := (Finset.range (Nat.floor R + 1)).filter (fun k ↦ recoveryBound ψs k ≤ R)
  obtain ⟨m, hmS, hmsup⟩ := Finset.exists_mem_eq_sup S
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), h0⟩⟩ id
  have hbd : (ψs (recoveryIdx ψs R)).curvatureSqIntegral ≤ R := by
    refine (recoveryBound_props ψs _).2.1.trans ?_
    change recoveryBound ψs (S.sup id) ≤ R
    rw [hmsup]; exact (Finset.mem_filter.1 hmS).2
  calc eps * (ψs (recoveryIdx ψs R)).curvatureSqIntegral ≤ eps * R :=
      mul_le_mul_of_nonneg_left hbd heps.le
    _ = Real.sqrt eps := by
      dsimp only [R]; conv_lhs => arg 1; rw [← Real.mul_self_sqrt heps.le]
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 heps).ne', mul_one]

private theorem limsup_curvPenalizedEnergy_le_of_recovery {d : ℕ} {ι : Type*} {l : Filter ι}
    [l.NeBot] {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {ε : ι → ℝ} {φ : ArcLengthCurve d} {ψs : ℕ → ArcLengthCurve d}
    (hψ_H2 : ∀ k, (ψs k).MemH2) (hψ_lim : Tendsto ψs atTop (𝓝 φ))
    {k : ι → ℕ} (hk_top : Tendsto k l atTop)
    (hpen : Tendsto (fun i ↦ ε i * (ψs (k i)).curvatureSqIntegral) l (𝓝 0)) :
    Tendsto (fun i ↦ ψs (k i)) l (𝓝 φ) ∧
      limsup (fun i ↦ curvPenalizedEnergy μ lam (ε i) p (ψs (k i))) l ≤
        ((avgDistCurveEnergy μ lam p φ : ℝ) : EReal) := by
  have hu : Tendsto (fun i ↦ ψs (k i)) l (𝓝 φ) := hψ_lim.comp hk_top
  have hlim : Tendsto (fun i ↦ curvPenalizedEnergy μ lam (ε i) p (ψs (k i))) l
      (𝓝 ((avgDistCurveEnergy μ lam p φ : ℝ) : EReal)) := by
    have hEq : (fun i ↦ curvPenalizedEnergy μ lam (ε i) p (ψs (k i))) =
        fun i ↦ ((avgDistCurveEnergy μ lam p (ψs (k i)) +
          ε i * (ψs (k i)).curvatureSqIntegral : ℝ) : EReal) :=
      funext fun i ↦ curvPenalizedEnergy_of_memH2 _ _ _ _ (hψ_H2 (k i))
    rw [hEq]
    have havg := ((continuous_avgDistCurveEnergy hsupp lam hp).tendsto φ).comp hu
    simpa only [Function.comp_def, id_eq, add_zero] using
      (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp (havg.add hpen)
  exact ⟨hu, le_of_eq hlim.limsup_eq⟩

/-- Filter-indexed `Γ`-convergence along `𝓝[>] (0 : ℝ)` (`ε → 0⁺`): for `d ≥ 2`, compactly
supported finite measure `μ`, `lam : ℝ`, and `0 ≤ p`, `ℰ_μ^{λ,ε,p} →_Γ E_μ^{λ,p}` on `𝒞`. -/
theorem tendstoGammaFilter_curvPenalizedEnergy {d : ℕ} (hd : 2 ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    TendstoGammaFilter (𝓝[>] (0 : ℝ)) (fun eps ↦ curvPenalizedEnergy μ lam eps p)
      (fun φ ↦ ((avgDistCurveEnergy μ lam p φ : ℝ) : EReal)) := by
  refine ⟨hasGammaLiminf_curvPenalizedEnergy hsupp lam hp
    (eventually_nhdsWithin_of_forall fun _ h ↦ le_of_lt h), fun φ ↦ ?_⟩
  obtain ⟨ψs, hψ_H2, _, hψ_lim⟩ := exists_memH2_tendsto_arcLengthCurve hd φ
  let k : ℝ → ℕ := fun eps ↦ recoveryIdx ψs (Real.sqrt eps)⁻¹
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hk_top : Tendsto k (𝓝[>] (0 : ℝ)) atTop := Filter.tendsto_atTop.2 fun K ↦ by
    have hpos : 0 < (recoveryBound ψs K)⁻¹ := inv_pos.2 (recoveryBound_props ψs K).2.2
    filter_upwards [self_mem_nhdsWithin, hsqrt.eventually (Iio_mem_nhds hpos)] with eps heps hlt
    exact recoveryIdx_ge ψs
      ((le_inv_comm₀ (recoveryBound_props ψs K).2.2 (Real.sqrt_pos.2 heps)).2 hlt.le)
  have hpen :
      Tendsto (fun eps ↦ eps * (ψs (k eps)).curvatureSqIntegral) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpos0 : 0 < (recoveryBound ψs 0)⁻¹ := inv_pos.2 (recoveryBound_props ψs 0).2.2
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun eps heps ↦
      mul_nonneg (le_of_lt heps) (ψs (k eps)).curvatureSqIntegral_nonneg) ?_ hsqrt
    filter_upwards [self_mem_nhdsWithin, hsqrt.eventually (Iio_mem_nhds hpos0)] with eps heps hlt
    exact recovery_mul_curv_le_sqrt ψs heps hlt
  exact ⟨fun eps ↦ ψs (k eps),
    limsup_curvPenalizedEnergy_le_of_recovery hsupp lam hp hψ_H2 hψ_lim hk_top hpen⟩

/-- **Lemma 2.6 (`\label{gamma}`, sequential `Γ`-convergence as `ε_n → 0`)**: for `d ≥ 2`, a
compactly supported finite measure `μ` on `ℝ^d`, `lam : ℝ`, `0 ≤ p` (in particular `0 < lam` and
`1 ≤ p`), and any sequence `ε_n ≥ 0` with `ε_n → 0`, the curvature-penalized functionals
`ℰ_μ^{λ,ε_n,p}` `Γ`-converge to `E_μ^{λ,p}` in the topology of `𝒞`. -/
theorem tendstoGamma_curvPenalizedEnergy {d : ℕ} (hd : 2 ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {εs : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ εs n) (hε_lim : Tendsto εs atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun n ↦ curvPenalizedEnergy μ lam (εs n) p)
      (fun φ ↦ ((avgDistCurveEnergy μ lam p φ : ℝ) : EReal)) := by
  refine ⟨hasGammaLiminf_curvPenalizedEnergy hsupp lam hp (Eventually.of_forall hε_nonneg),
    fun φ ↦ ?_⟩
  obtain ⟨ψs, hψ_H2, _, hψ_lim⟩ := exists_memH2_tendsto_arcLengthCurve hd φ
  let k : ℕ → ℕ := fun n ↦ if εs n = 0 then n else recoveryIdx ψs (Real.sqrt (εs n))⁻¹
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (εs n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hε_lim
  have hk_top : Tendsto k atTop atTop := Filter.tendsto_atTop.2 fun K ↦ by
    have hpos : 0 < (recoveryBound ψs K)⁻¹ := inv_pos.2 (recoveryBound_props ψs K).2.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsqrt.eventually (Iio_mem_nhds hpos))
    refine eventually_atTop.2 ⟨max N K, fun n hn ↦ ?_⟩
    dsimp only [k]; split_ifs with h0
    · exact (le_max_right N K).trans hn
    · exact recoveryIdx_ge ψs ((le_inv_comm₀ (recoveryBound_props ψs K).2.2
        (Real.sqrt_pos.2 (lt_of_le_of_ne (hε_nonneg n) (Ne.symm h0)))).2
        (hN n ((le_max_left N K).trans hn)).le)
  have hpen : Tendsto (fun n ↦ εs n * (ψs (k n)).curvatureSqIntegral) atTop (𝓝 0) := by
    have hpos0 : 0 < (recoveryBound ψs 0)⁻¹ := inv_pos.2 (recoveryBound_props ψs 0).2.2
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (hε_nonneg n) (ψs (k n)).curvatureSqIntegral_nonneg) ?_ hsqrt
    filter_upwards [hsqrt.eventually (Iio_mem_nhds hpos0)] with n hlt
    by_cases h0 : εs n = 0
    · simp [h0]
    · have hkn : k n = recoveryIdx ψs (Real.sqrt (εs n))⁻¹ :=
        ite_eq_right_iff.2 fun h ↦ (h0 h).elim
      rw [hkn]
      exact recovery_mul_curv_le_sqrt ψs (lt_of_le_of_ne (hε_nonneg n) (Ne.symm h0)) hlt
  exact ⟨fun n ↦ ψs (k n),
    limsup_curvPenalizedEnergy_le_of_recovery hsupp lam hp hψ_H2 hψ_lim hk_top hpen⟩

/-! ### Sharpness & benchmark witnesses: right-angle corner in `ℝ²` and 1D tent curve -/

private noncomputable def cornerRaw (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then t • EuclideanSpace.single 0 1
  else EuclideanSpace.single 0 1 + (t - 1) • EuclideanSpace.single 1 1

private theorem lipschitzWith_cornerRaw : LipschitzWith 1 cornerRaw := by
  have he := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have h1 : LipschitzWith 1 (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, ← sub_smul, norm_smul,
        Real.norm_eq_abs, he.1 0, mul_one]
  have h2 : LipschitzWith 1 (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (t - 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub,
        ← sub_smul, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, he.1 1, mul_one]
  exact lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
    unfold cornerRaw
    simpa only [max_self] using dist_if_le_mul h1 h2 (by simp) s t

/-- Explicit unit-speed right-angle corner curve on `[0, 2]` in `ℝ²`: `t ↦ (t, 0)` on `[0, 1]`
and `t ↦ (1, t - 1)` on `[1, 2]`. -/
noncomputable def rightAngleCornerCurve : ArcLengthCurve 2 where
  domainLen := 2
  domainLen_nonneg := by norm_num
  toFun := fun t ↦ cornerRaw (projIcc 0 2 (by norm_num) t : ℝ)
  eq_projIcc := fun t ↦ by rw [clampedIcc_idem (by norm_num) t]
  lipschitzOn := ⟨1, fun s hs t ht ↦ by
    simp only [projIcc_of_mem (by norm_num) hs, projIcc_of_mem (by norm_num) ht]
    exact lipschitzWith_cornerRaw s t⟩
  unit_speed := by
    have he := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_iff.2 (show volume {t : ℝ | ¬ (t ≠ 1)} = 0 by simp)] with t hne ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : (fun r ↦ cornerRaw (projIcc 0 2 (by norm_num) r : ℝ)) =ᶠ[𝓝 t]
          fun r ↦ r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with r hr
        rw [projIcc_of_mem (by norm_num) ⟨hr.1.le, by linarith [hr.2]⟩]; simp [cornerRaw, hr.2.le]
      rw [heq.deriv_eq,
        ((hasDerivAt_id' t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).deriv,
        one_smul, he.1 0]
    · have heq : (fun r ↦ cornerRaw (projIcc 0 2 (by norm_num) r : ℝ)) =ᶠ[𝓝 t]
          fun r ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (r - 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt ht.2] with r hr
        rw [projIcc_of_mem (by norm_num) ⟨by linarith [hr.1], hr.2.le⟩]
        simp [cornerRaw, not_le.2 hr.1]
      rw [heq.deriv_eq, (((hasDerivAt_id' t).sub_const 1).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) |>.const_add _).deriv, one_smul, he.1 1]

/-- Domain length of `rightAngleCornerCurve` equals `2`. -/
@[simp]
theorem rightAngleCornerCurve_domainLen : rightAngleCornerCurve.domainLen = 2 := by rfl

/-- Total-variation length of `rightAngleCornerCurve` equals `2`. -/
@[simp]
theorem rightAngleCornerCurve_length : rightAngleCornerCurve.length = 2 := by
  rw [ArcLengthCurve.length_eq_domainLen, rightAngleCornerCurve_domainLen]

/-- `rightAngleCornerCurve` does not belong to `H²([0, 2]; ℝ²)`, because its first coordinate has
distinct left and right derivative limits `1 ≠ 0` at `t = 1`. -/
theorem not_memH2_rightAngleCornerCurve : ¬ rightAngleCornerCurve.MemH2 := by
  rw [ArcLengthCurve.memH2_def]
  intro hH2
  have h0 := hH2 (by rw [rightAngleCornerCurve_length]; norm_num) 0
  rw [rightAngleCornerCurve_length] at h0
  let g : ℝ → ℝ := fun t ↦ rightAngleCornerCurve t 0
  have hg_cont : Continuous g := (EuclideanSpace.proj 0).continuous.comp
    rightAngleCornerCurve.continuous
  have hg_eval : ∀ r : ℝ, g r = cornerRaw (projIcc 0 2 (by norm_num) r : ℝ) 0 := fun _ ↦ rfl
  have hgL : Tendsto (deriv g) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have heq : g =ᶠ[𝓝 t] fun r : ℝ ↦ r := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [hg_eval, projIcc_of_mem (by norm_num) ⟨hr.1.le, by linarith [hr.2]⟩]
      simp [cornerRaw, hr.2.le]
    rw [heq.deriv_eq, deriv_id'']
  have hgR : Tendsto (deriv g) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with t ht
    have heq : g =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [hg_eval, projIcc_of_mem (by norm_num) ⟨by linarith [hr.1], hr.2.le⟩]
      simp [cornerRaw, not_le.2 hr.1]
    rw [heq.deriv_eq, deriv_const]
  exact Wkp.not_exists_value_ae_eq_of_deriv_jump (a := 0) (b := 2) (c := 1) (p := 2)
    zero_lt_one one_lt_two hg_cont.continuousOn hg_cont.continuousOn hgL hgR one_ne_zero h0

/-- The curvature-penalized energy of `rightAngleCornerCurve` is identically `⊤` for every `ε`,
separating its pointwise limit (`⊤`) from its finite `Γ`-limit `avgDistCurveEnergy`. -/
theorem curvPenalizedEnergy_rightAngleCornerCurve
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) (lam eps p : ℝ) :
    curvPenalizedEnergy μ lam eps p rightAngleCornerCurve = ⊤ :=
  curvPenalizedEnergy_of_not_memH2 _ _ _ _ not_memH2_rightAngleCornerCurve

/-- Folded unit-speed tent curve `t ↦ |t - 1|` on `[0, 2]` in `ℝ¹`, witnessing the necessity of
`d ≥ 2` in `exists_memH2_tendsto_arcLengthCurve` and Lemma 2.6. -/
noncomputable def tentCurve1D : ArcLengthCurve 1 where
  domainLen := 2
  domainLen_nonneg := by norm_num
  toFun := fun t ↦ |(projIcc 0 2 (by norm_num) t : ℝ) - 1| • EuclideanSpace.single 0 1
  eq_projIcc := fun t ↦ by rw [clampedIcc_idem (by norm_num) t]
  lipschitzOn := ⟨1, fun s hs t ht ↦ by
    have he := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    apply ENNReal.ofReal_le_ofReal
    simp only [projIcc_of_mem (by norm_num) hs, projIcc_of_mem (by norm_num) ht, dist_eq_norm,
      ← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one]
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (s - 1) (t - 1)⟩
  unit_speed := by
    have he := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_iff.2 (show volume {t : ℝ | ¬ (t ≠ 1)} = 0 by simp)] with t hne ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : (fun r ↦ |(projIcc 0 2 (by norm_num) r : ℝ) - 1| •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =ᶠ[𝓝 t]
          fun r ↦ (1 - r) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with r hr
        rw [projIcc_of_mem (by norm_num) ⟨hr.1.le, by linarith [hr.2]⟩,
          abs_of_neg (sub_neg.2 hr.2), neg_sub]
      rw [heq.deriv_eq, (((hasDerivAt_id' t).const_sub 1).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).deriv, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_one, one_mul, he]
    · have heq : (fun r ↦ |(projIcc 0 2 (by norm_num) r : ℝ) - 1| •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =ᶠ[𝓝 t]
          fun r ↦ (r - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt ht.2] with r hr
        rw [projIcc_of_mem (by norm_num) ⟨by linarith [hr.1], hr.2.le⟩,
          abs_of_pos (sub_pos.2 hr.1)]
      rw [heq.deriv_eq, (((hasDerivAt_id' t).sub_const 1).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).deriv, one_smul, he]

/-- Domain length of `tentCurve1D` equals `2`. -/
@[simp]
theorem tentCurve1D_domainLen : tentCurve1D.domainLen = 2 := by rfl

/-- Total-variation length of `tentCurve1D` equals `2`. -/
@[simp]
theorem tentCurve1D_length : tentCurve1D.length = 2 := by
  rw [ArcLengthCurve.length_eq_domainLen, tentCurve1D_domainLen]

/-- Every `H²` unit-speed curve in `ℝ¹` has distance at least `1 / 2` from `tentCurve1D`, since
a continuous unit-norm velocity in `ℝ¹` is constant `±1`, forcing the curve to be affine. -/
theorem half_le_dist_tentCurve1D_of_memH2 {ψ : ArcLengthCurve 1} (hH2 : ψ.MemH2) :
    (1 / 2 : ℝ) ≤ dist ψ tentCurve1D := by
  have hmid : 2 * ψ (ψ.length / 2) 0 = ψ 0 0 + ψ ψ.length 0 := by
    rcases eq_or_lt_of_le ψ.length_nonneg with h0 | hL
    · rw [← h0]; simp; ring
    · let f : ℝ → ℝ := fun r ↦ ψ.tangentMap hL hH2 (projIcc 0 ψ.length hL.le r) 0
      have hf_cont : Continuous f :=
        (EuclideanSpace.proj 0).continuous.comp
          ((ψ.tangentMap hL hH2).continuous.comp continuous_projIcc)
      have hf_abs : ∀ r, |f r| = 1 := fun r ↦ by
        have h1 := ψ.norm_tangentMap hL hH2 (projIcc 0 ψ.length hL.le r)
        rw [EuclideanSpace.norm_eq] at h1
        simpa [f, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using h1
      have hf_const : ∀ r ∈ Icc 0 ψ.length, f r = f 0 := fun r hr ↦ by
        rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).1 (hf_abs 0) with h0 | h0 <;>
          rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).1 (hf_abs r) with hr' | hr'
        · exact hr'.trans h0.symm
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hr.1 hf_cont.continuousOn
            (show (0 : ℝ) ∈ Icc (f r) (f 0) by rw [h0, hr']; norm_num)
          have := hf_abs c; rw [hc, abs_zero] at this; norm_num at this
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hr.1 hf_cont.continuousOn
            (show (0 : ℝ) ∈ Icc (f 0) (f r) by rw [h0, hr']; norm_num)
          have := hf_abs c; rw [hc, abs_zero] at this; norm_num at this
        · exact hr'.trans h0.symm
      have haff : ∀ r ∈ Icc 0 ψ.length, ψ r 0 = ψ 0 0 + r * f 0 := fun r hr ↦ by
        have hsub := ψ.sub_eq_intervalIntegral_tangentMap hL hH2 (left_mem_Icc.2 hL.le) hr
        have hint : IntervalIntegrable (fun s ↦ ψ.tangentMap hL hH2 (projIcc 0 ψ.length hL.le s))
            volume 0 r :=
          ((ψ.tangentMap hL hH2).continuous.comp continuous_projIcc).intervalIntegrable 0 r
        have hcoord : ψ r 0 - ψ 0 0 = ∫ s in (0 : ℝ)..r, f s := by
          have h1 := congrArg (EuclideanSpace.proj (0 : Fin 1)) hsub
          rw [← (EuclideanSpace.proj (0 : Fin 1)).intervalIntegral_comp_comm hint] at h1
          exact h1
        have hcongr : ∫ s in (0 : ℝ)..r, f s = ∫ _s in (0 : ℝ)..r, f 0 :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hr.1] at hs; exact hf_const s ⟨hs.1, hs.2.trans hr.2⟩
        rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcoord; linarith
      rw [haff (ψ.length / 2) ⟨by linarith, by linarith⟩, haff ψ.length (right_mem_Icc.2 hL.le)]
      ring
  have htent : ∀ t ∈ Icc (0 : ℝ) 2, tentCurve1D t 0 = |t - 1| := fun t ht ↦ by
    change (|(projIcc 0 2 (by norm_num) t : ℝ) - 1| •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = |t - 1|
    rw [projIcc_of_mem (by norm_num) ht]; simp
  have hnorm_ge : ∀ α : ArcLengthCurve 1, 2 * α (α.length / 2) 0 = α 0 0 + α α.length 0 →
      (1 / 2 : ℝ) ≤ ‖α.toConstSpeedMap - tentCurve1D.toConstSpeedMap‖ := fun α hα ↦ by
    set D := ‖α.toConstSpeedMap - tentCurve1D.toConstSpeedMap‖
    have hpt : ∀ (s : Icc (0 : ℝ) 1), |α (s.1 * α.length) 0 - tentCurve1D (s.1 * 2) 0| ≤ D :=
      fun s ↦ by
        simpa [ArcLengthCurve.toConstSpeedMap_apply, tentCurve1D_length, Real.norm_eq_abs] using
          (PiLp.norm_apply_le ((α.toConstSpeedMap - tentCurve1D.toConstSpeedMap) s) 0).trans
            (ContinuousMap.norm_coe_le_norm (α.toConstSpeedMap - tentCurve1D.toConstSpeedMap) s)
    have h0 : |α 0 0 - 1| ≤ D := by
      have := hpt ⟨0, le_rfl, zero_le_one⟩
      rw [zero_mul, zero_mul, htent 0 (by norm_num)] at this; norm_num at this; exact this
    have h1 : |α (α.length / 2) 0| ≤ D := by
      have := hpt ⟨1 / 2, by norm_num, by norm_num⟩
      rw [show (1 / 2 : ℝ) * α.length = α.length / 2 by ring,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, htent 1 (by norm_num)] at this
      simpa using this
    have h2 : |α α.length 0 - 1| ≤ D := by
      have := hpt ⟨1, zero_le_one, le_rfl⟩
      rw [one_mul, one_mul, htent 2 (by norm_num)] at this; norm_num at this; exact this
    linarith [(abs_le.1 h0).1, (abs_le.1 h1).2, (abs_le.1 h2).1]
  have hmid_rev : 2 * ψ.reverse (ψ.reverse.length / 2) 0 =
      ψ.reverse 0 0 + ψ.reverse ψ.reverse.length 0 := by
    simp only [ArcLengthCurve.reverse_apply, ArcLengthCurve.reverse_length, sub_zero, sub_self]
    rw [show ψ.length - ψ.length / 2 = ψ.length / 2 by ring, hmid, add_comm]
  rw [ArcLengthCurve.dist_eq]
  linarith [le_min (hnorm_ge ψ hmid) (hnorm_ge ψ.reverse hmid_rev),
    abs_nonneg (ψ.length - tentCurve1D.length)]

/-- Sharpness of `d ≥ 2`: in dimension `d = 1`, no sequence of `H²` unit-speed curves in `𝒞`
converges to `tentCurve1D`. -/
theorem not_exists_memH2_tendsto_tentCurve1D :
    ¬ ∃ ψs : ℕ → ArcLengthCurve 1,
      (∀ k, (ψs k).MemH2) ∧ Tendsto ψs atTop (𝓝 tentCurve1D) := by
  rintro ⟨ψs, hH2, hlim⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 2) (by norm_num)
  linarith [half_le_dist_tentCurve1D_of_memH2 (hH2 N), hN N le_rfl]

end Papers.arxiv_2012_14532
