module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Index Functions, Sub-linearity, and Qualification Bounds

This module formalizes index functions, sub-linear index functions, canonical power and
logarithmic source-condition profiles, the noise amplification index function
$\lambda(\alpha) = \alpha^{\varkappa} / K_2$, and the Mathé–Pereverzev Tikhonov qualification
inequality from Section 2.1, Section 2.2, and Section 3.2 of `arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.IsIndexFunction`: continuous, non-decreasing functions
  $\varphi \colon (0, \infty) \to (0, \infty)$ with $\lim_{t \to 0^+} \varphi(t) = 0$.
* `Papers.arxiv_2012_11216.IsSublinearIndexFunction`: index functions $\varphi$ for which
  $t \mapsto t / \varphi(t)$ is non-decreasing on $(0, t_0]$ for some $t_0 > 0$.
* `Papers.arxiv_2012_11216.extZero`: canonical extension of an index function by $0$ on
  $(-\infty, 0]$, continuous and non-decreasing on $[0, \infty)$.
* `Papers.arxiv_2012_11216.IsSublinearIndexFunction.of_concaveOn`: every index function concave
  on $(0, \infty)$ is sub-linear.
* `Papers.arxiv_2012_11216.IsSublinearIndexFunction.rpow_mul_of_rpow_sublinear` and
  `Papers.arxiv_2012_11216.qualification_rpow_mul_bound`: sub-linearity of
  $t \mapsto t^\theta \psi(t)$ for $0 \le \theta \le \frac{2a + 1}{2a + 2}$ whenever
  $\psi^{2a + 2}$ is sub-linear, and the resulting pointwise qualification bound for classical
  Tikhonov residual filters.
* `Papers.arxiv_2012_11216.noiseLambda`: the noise amplification function
  $\lambda(\alpha) = \alpha^{\varkappa} / K_2$.
* `Papers.arxiv_2012_11216.powerIndex` and `Papers.arxiv_2012_11216.logIndex`: power-type
  (Hölder) and logarithmic low-order smoothness index functions, together with sub-linearity and
  sharpness checks.

## Source correspondence

* `hhmp.tex`, Section 2.1, Definition 1 (lines 376–379):
  `IsIndexFunction`, `IsSublinearIndexFunction`.
* `hhmp.tex`, Section 2.2, Proof of Theorem 1 (lines 434–458):
  `IsSublinearIndexFunction.rpow_mul_of_rpow_sublinear`,
  `IsSublinearIndexFunction.qualification_bound`, `qualification_rpow_mul_bound`.
* `hhmp.tex`, Example 1 (, lines 468–487):
  `powerIndex`, `isIndexFunction_powerIndex`, `isSublinearIndexFunction_powerIndex`,
  `not_isSublinearIndexFunction_powerIndex_of_one_lt`,
  `isSublinearIndexFunction_powerIndex_oversmoothing`.
* `hhmp.tex`, Example 2 (, lines 491–506):
  `logIndex`, `isIndexFunction_logIndex`, `isSublinearIndexFunction_logIndex_rpow`.
* `hhmp.tex`, Example 3 (, line 521):
  `IsSublinearIndexFunction.of_concaveOn`.
* `hhmp.tex`, Section 3.2 (, lines 708–715):
  `noiseLambda`, `isIndexFunction_noiseLambda`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2012_11216

/-! ### Index functions and canonical zero extension -/

/-- A function `φ : ℝ → ℝ` is an *index function* on `(0, ∞)` if it is strictly positive,
continuous, and non-decreasing on `(0, ∞)` and satisfies `lim_{t → 0⁺} φ(t) = 0`. Only values of
`φ` on `(0, ∞)` enter the predicate. -/
def IsIndexFunction (φ : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < φ t) ∧
    ContinuousOn φ (Ioi 0) ∧
    MonotoneOn φ (Ioi 0) ∧
    Tendsto φ (𝓝[>] 0) (𝓝 0)

theorem isIndexFunction_def (φ : ℝ → ℝ) :
    IsIndexFunction φ ↔
      (∀ t > 0, 0 < φ t) ∧
        ContinuousOn φ (Ioi 0) ∧
        MonotoneOn φ (Ioi 0) ∧
        Tendsto φ (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isIndexFunction_iff {φ : ℝ → ℝ} :
    IsIndexFunction φ ↔
      (∀ t > 0, 0 < φ t) ∧
        ContinuousOn φ (Ioi 0) ∧
        MonotoneOn φ (Ioi 0) ∧
        Tendsto φ (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- An index function takes strictly positive values on `(0, ∞)`. -/
theorem IsIndexFunction.pos {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {t : ℝ} (ht : 0 < t) :
    0 < φ t :=
  hφ.1 t ht

/-- An index function is nonnegative on `(0, ∞)`. -/
theorem IsIndexFunction.nonneg {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {t : ℝ} (ht : 0 < t) :
    0 ≤ φ t :=
  (hφ.pos ht).le

/-- An index function is continuous on `(0, ∞)`. -/
theorem IsIndexFunction.continuousOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    ContinuousOn φ (Ioi 0) :=
  hφ.2.1

/-- An index function is non-decreasing on `(0, ∞)`. -/
theorem IsIndexFunction.monotoneOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    MonotoneOn φ (Ioi 0) :=
  hφ.2.2.1

/-- An index function tends to `0` from the right at `0`. -/
theorem IsIndexFunction.tendsto_zero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Tendsto φ (𝓝[>] 0) (𝓝 0) :=
  hφ.2.2.2

/-- `IsIndexFunction` depends only on the restriction to `(0, ∞)`. -/
theorem IsIndexFunction.congr {φ ψ : ℝ → ℝ} (hφ : IsIndexFunction φ) (heq : EqOn φ ψ (Ioi 0)) :
    IsIndexFunction ψ :=
  ⟨fun _ ht ↦ heq ht ▸ hφ.pos ht,
    hφ.continuousOn.congr heq.symm,
    hφ.monotoneOn.congr heq,
    hφ.tendsto_zero.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ ht ↦ heq ht))⟩

/-- Scaling an index function by a positive constant yields an index function. -/
theorem IsIndexFunction.const_mul {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {c : ℝ} (hc : 0 < c) :
    IsIndexFunction (fun t ↦ c * φ t) := by
  refine ⟨fun t ht ↦ mul_pos hc (hφ.pos ht),
    continuousOn_const.mul hφ.continuousOn,
    fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hφ.monotoneOn hx hy hxy) hc.le, ?_⟩
  simpa only [mul_zero] using hφ.tendsto_zero.const_mul c

/-- Raising an index function to a positive real power yields an index function. -/
theorem IsIndexFunction.rpow {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {p : ℝ} (hp : 0 < p) :
    IsIndexFunction (fun t ↦ (φ t) ^ p) := by
  refine ⟨fun t ht ↦ Real.rpow_pos_of_pos (hφ.pos ht) p,
    hφ.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le,
    fun x hx y hy hxy ↦ Real.rpow_le_rpow (hφ.nonneg hx) (hφ.monotoneOn hx hy hxy) hp.le, ?_⟩
  simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hφ.tendsto_zero

/-- Multiplying two index functions yields an index function. -/
theorem IsIndexFunction.mul {φ ψ : ℝ → ℝ} (hφ : IsIndexFunction φ) (hψ : IsIndexFunction ψ) :
    IsIndexFunction (fun t ↦ φ t * ψ t) := by
  refine ⟨fun t ht ↦ mul_pos (hφ.pos ht) (hψ.pos ht),
    hφ.continuousOn.mul hψ.continuousOn,
    fun x hx y hy hxy ↦ mul_le_mul (hφ.monotoneOn hx hy hxy) (hψ.monotoneOn hx hy hxy)
      (hψ.nonneg hx) (hφ.nonneg hy), ?_⟩
  simpa only [mul_zero] using hφ.tendsto_zero.mul hψ.tendsto_zero

/-- Canonical extension of `φ : ℝ → ℝ` by `0` on `(-∞, 0]`, used for continuous functional calculus
on positive self-adjoint operators whose spectrum may contain `0`. -/
noncomputable def extZero (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then φ t else 0

theorem extZero_def (φ : ℝ → ℝ) (t : ℝ) : extZero φ t = if 0 < t then φ t else 0 :=
  rfl

@[simp, grind =]
theorem extZero_of_pos (φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : extZero φ t = φ t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp, grind =]
theorem extZero_of_nonpos (φ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : extZero φ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Evaluating `extZero φ` at `0` gives `0`. -/
theorem extZero_zero (φ : ℝ → ℝ) : extZero φ 0 = 0 :=
  extZero_of_nonpos φ le_rfl

/-- `extZero φ` agrees with `φ` on `(0, ∞)`. -/
theorem eqOn_extZero (φ : ℝ → ℝ) : EqOn (extZero φ) φ (Ioi 0) :=
  fun _ ht ↦ extZero_of_pos φ ht

/-- `extZero φ` is an index function if and only if `φ` is an index function. -/
theorem isIndexFunction_extZero_iff {φ : ℝ → ℝ} :
    IsIndexFunction (extZero φ) ↔ IsIndexFunction φ :=
  ⟨fun h ↦ h.congr (eqOn_extZero φ), fun h ↦ h.congr (eqOn_extZero φ).symm⟩

/-- For an index function `φ`, `extZero φ` is nonnegative everywhere on `ℝ`. -/
theorem IsIndexFunction.extZero_nonneg {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) (t : ℝ) :
    0 ≤ extZero φ t := by
  by_cases ht : 0 < t
  · rw [extZero_of_pos φ ht]
    exact hφ.nonneg ht
  · rw [extZero_of_nonpos φ (not_lt.mp ht)]

/-- For an index function `φ`, `extZero φ` is non-decreasing on `[0, ∞)`. -/
theorem IsIndexFunction.monotoneOn_extZero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    MonotoneOn (extZero φ) (Ici 0) := by
  intro x hx y _ hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rw [extZero_zero]
    exact hφ.extZero_nonneg y
  · have hypos : 0 < y := hxpos.trans_le hxy
    rw [extZero_of_pos φ hxpos, extZero_of_pos φ hypos]
    exact hφ.monotoneOn hxpos hypos hxy

/-- For an index function `φ`, `extZero φ` is continuous on all of `ℝ`. -/
theorem IsIndexFunction.continuous_extZero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Continuous (extZero φ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Iio 0, Iio_mem_nhds hneg, fun s hs ↦ (extZero_of_nonpos φ (mem_Iio.mp hs).le).symm⟩)
  · rw [ContinuousAt, extZero_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ.tendsto_zero ε hε
    filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with s hs
    by_cases hspos : 0 < s
    · rw [extZero_of_pos φ hspos]
      exact hδ hspos hs
    · rw [extZero_of_nonpos φ (not_lt.mp hspos), dist_self]
      exact hε
  · have hcont := hφ.continuousOn.continuousAt (Ioi_mem_nhds hpos)
    exact hcont.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioi 0, Ioi_mem_nhds hpos, fun s hs ↦ (extZero_of_pos φ hs).symm⟩)

/-- For an index function `φ`, `extZero φ` is continuous on `[0, ∞)`. -/
theorem IsIndexFunction.continuousOn_extZero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    ContinuousOn (extZero φ) (Ici 0) :=
  hφ.continuous_extZero.continuousOn

/-! ### Sub-linear index functions and qualification bounds -/

/-- An index function `φ` is *sub-linear* if there exists `t₀ > 0` such that `t ↦ t / φ(t)` is
non-decreasing on `(0, t₀]`. -/
def IsSublinearIndexFunction (φ : ℝ → ℝ) : Prop :=
  IsIndexFunction φ ∧ ∃ t₀ > 0, MonotoneOn (fun t ↦ t / φ t) (Ioc 0 t₀)

theorem isSublinearIndexFunction_def (φ : ℝ → ℝ) :
    IsSublinearIndexFunction φ ↔
      IsIndexFunction φ ∧ ∃ t₀ > 0, MonotoneOn (fun t ↦ t / φ t) (Ioc 0 t₀) :=
  Iff.rfl

@[simp, grind =]
theorem isSublinearIndexFunction_iff {φ : ℝ → ℝ} :
    IsSublinearIndexFunction φ ↔
      IsIndexFunction φ ∧ ∃ t₀ > 0, MonotoneOn (fun t ↦ t / φ t) (Ioc 0 t₀) :=
  Iff.rfl

/-- Every sub-linear index function is an index function. -/
theorem IsSublinearIndexFunction.isIndexFunction {φ : ℝ → ℝ} (hφ : IsSublinearIndexFunction φ) :
    IsIndexFunction φ :=
  hφ.1

/-- `IsSublinearIndexFunction` depends only on the restriction to `(0, ∞)`. -/
theorem IsSublinearIndexFunction.congr {φ ψ : ℝ → ℝ} (hφ : IsSublinearIndexFunction φ)
    (heq : EqOn φ ψ (Ioi 0)) : IsSublinearIndexFunction ψ := by
  obtain ⟨hidx, t₀, ht₀, hmono⟩ := hφ
  refine ⟨hidx.congr heq, t₀, ht₀, hmono.congr ?_⟩
  intro t ht
  simp only [heq ht.1]

/-- Scaling a sub-linear index function by a positive constant preserves sub-linearity. -/
theorem IsSublinearIndexFunction.const_mul {φ : ℝ → ℝ} (hφ : IsSublinearIndexFunction φ)
    {c : ℝ} (hc : 0 < c) : IsSublinearIndexFunction (fun t ↦ c * φ t) := by
  obtain ⟨hidx, t₀, ht₀, hmono⟩ := hφ
  refine ⟨hidx.const_mul hc, t₀, ht₀, fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  have h1 : x / (c * φ x) = c⁻¹ * (x / φ x) := by ring
  have h2 : y / (c * φ y) = c⁻¹ * (y / φ y) := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (hmono hx hy hxy) (inv_nonneg.mpr hc.le)

/-- Every index function that is concave on `(0, ∞)` is sub-linear on `(0, 1]`. -/
theorem IsSublinearIndexFunction.of_concaveOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ)
    (hconc : ConcaveOn ℝ (Ioi 0) φ) : IsSublinearIndexFunction φ := by
  refine ⟨hφ, 1, zero_lt_one, fun s hs t ht hst ↦ ?_⟩
  dsimp only
  rcases eq_or_lt_of_le hst with rfl | hslt
  · exact le_rfl
  have hspos : 0 < s := hs.1
  have htpos : 0 < t := ht.1
  have hφs : 0 < φ s := hφ.pos hspos
  have hφt : 0 < φ t := hφ.pos htpos
  suffices hmul : (s / t) * φ t ≤ φ s by
    rw [div_le_div_iff₀ hφs hφt]
    have hmul' := mul_le_mul_of_nonneg_left hmul htpos.le
    calc
      s * φ t = t * ((s / t) * φ t) := by field_simp
      _ ≤ t * φ s := hmul'
  have hbound : ∀ ε ∈ Ioo 0 s, ((s - ε) / (t - ε)) * φ t ≤ φ s := by
    intro ε hε
    have hεpos : 0 < ε := hε.1
    have hεs : ε < s := hε.2
    have hεt : ε < t := hεs.trans hslt
    have hte_pos : 0 < t - ε := sub_pos.mpr hεt
    set a := (t - s) / (t - ε)
    set b := (s - ε) / (t - ε)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hslt.le) hte_pos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hεs.le) hte_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      rw [← add_div, sub_add_sub_cancel, div_self hte_pos.ne']
    have hcomb : a • ε + b • t = s := by
      simp only [smul_eq_mul, a, b]
      field_simp
      ring
    have hval := hconc.2 hεpos htpos ha hb hab
    rw [hcomb] at hval
    simp only [smul_eq_mul] at hval
    have haφ : 0 ≤ a * φ ε := mul_nonneg ha (hφ.nonneg hεpos)
    linarith
  have hlim : Tendsto (fun ε ↦ ((s - ε) / (t - ε)) * φ t) (𝓝[>] 0) (𝓝 ((s / t) * φ t)) := by
    have hnum : Tendsto (fun ε : ℝ ↦ s - ε) (𝓝[>] 0) (𝓝 (s - 0)) :=
      (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝 (t - 0)) :=
      (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_zero] at hnum hden
    exact (hnum.div hden htpos.ne').mul_const (φ t)
  refine le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [Iio_mem_nhds hspos] with ε hεlt hεgt
  exact hbound ε ⟨hεgt, hεlt⟩

/-- If `ψ` is an index function such that `t ↦ (ψ t) ^ (2 * a + 2)` is sub-linear (`a > 0`), then
for every `0 ≤ θ ≤ (2 * a + 1) / (2 * a + 2)`, `t ↦ t ^ θ * ψ t` is a sub-linear index
function. -/
theorem IsSublinearIndexFunction.rpow_mul_of_rpow_sublinear {ψ : ℝ → ℝ} {a θ : ℝ}
    (ha : 0 < a) (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (2 * a + 1) / (2 * a + 2)) :
    IsSublinearIndexFunction (fun t ↦ t ^ θ * ψ t) := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  have hidx : IsIndexFunction (fun t ↦ t ^ θ * ψ t) := by
    rcases eq_or_lt_of_le hθ0 with rfl | hθpos
    · refine hψ.congr fun t _ ↦ ?_
      simp
    · have htθ : IsIndexFunction (fun t ↦ t ^ θ) := by
        refine ⟨fun t ht ↦ Real.rpow_pos_of_pos ht θ,
          continuousOn_id.rpow_const fun _ _ ↦ Or.inr hθpos.le,
          fun x hx y _ hxy ↦ Real.rpow_le_rpow (mem_Ioi.mp hx).le hxy hθpos.le, ?_⟩
        simpa only [Real.zero_rpow hθpos.ne'] using
          (Real.continuousAt_rpow_const 0 θ (Or.inr hθpos.le)).tendsto.mono_left
            nhdsWithin_le_nhds
      exact htθ.mul hψ
  obtain ⟨_, t₀, ht₀, hmono⟩ := hsub
  refine ⟨hidx, t₀, ht₀, fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  have hxpos : 0 < x := hx.1
  have hypos : 0 < y := hy.1
  have hqx : 0 < x / (x ^ θ * ψ x) :=
    div_pos hxpos (mul_pos (Real.rpow_pos_of_pos hxpos θ) (hψ.pos hxpos))
  have hqy : 0 < y / (y ^ θ * ψ y) :=
    div_pos hypos (mul_pos (Real.rpow_pos_of_pos hypos θ) (hψ.pos hypos))
  have hexp_nonneg : 0 ≤ (1 - θ) * (2 * a + 2) - 1 := by
    have hmul : θ * (2 * a + 2) ≤ 2 * a + 1 := (le_div_iff₀ h2a2).mp hθ1
    linarith
  have hident (t : ℝ) (ht : 0 < t) :
      (t / (t ^ θ * ψ t)) ^ (2 * a + 2) =
        t ^ ((1 - θ) * (2 * a + 2) - 1) * (t / (ψ t) ^ (2 * a + 2)) := by
    have hψt : 0 < ψ t := hψ.pos ht
    have htθ : 0 < t ^ θ := Real.rpow_pos_of_pos ht θ
    rw [Real.div_rpow ht.le (mul_pos htθ hψt).le, Real.mul_rpow htθ.le hψt.le,
      ← Real.rpow_mul ht.le]
    have hnum : t ^ (2 * a + 2) / t ^ (θ * (2 * a + 2)) =
        t ^ ((1 - θ) * (2 * a + 2) - 1) * t := by
      rw [← Real.rpow_sub ht]
      have hsplit : 2 * a + 2 - θ * (2 * a + 2) = ((1 - θ) * (2 * a + 2) - 1) + 1 := by ring
      rw [hsplit, Real.rpow_add ht, Real.rpow_one]
    calc
      t ^ (2 * a + 2) / (t ^ (θ * (2 * a + 2)) * ψ t ^ (2 * a + 2))
          = (t ^ (2 * a + 2) / t ^ (θ * (2 * a + 2))) / ψ t ^ (2 * a + 2) :=
        (div_div _ _ _).symm
      _ = (t ^ ((1 - θ) * (2 * a + 2) - 1) * t) / ψ t ^ (2 * a + 2) := by rw [hnum]
      _ = t ^ ((1 - θ) * (2 * a + 2) - 1) * (t / ψ t ^ (2 * a + 2)) := mul_div_assoc _ _ _
  have hpow_le : (x / (x ^ θ * ψ x)) ^ (2 * a + 2) ≤ (y / (y ^ θ * ψ y)) ^ (2 * a + 2) := by
    rw [hident x hxpos, hident y hypos]
    exact mul_le_mul (Real.rpow_le_rpow hxpos.le hxy hexp_nonneg) (hmono hx hy hxy)
      (div_nonneg hxpos.le (Real.rpow_nonneg (hψ.nonneg hxpos) _))
      (Real.rpow_nonneg hypos.le _)
  by_contra! hlt
  exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow hqy.le hlt h2a2)

/-- Mathé–Pereverzev qualification bound: every sub-linear index function `χ` is a qualification
for classical Tikhonov regularization on `[0, M]`, i.e., there exists `C > 0` such that
`(α / (t + α)) * extZero χ t ≤ C * χ α` for all `α > 0` and `t ∈ [0, M]`. -/
theorem IsSublinearIndexFunction.qualification_bound {χ : ℝ → ℝ}
    (hχ : IsSublinearIndexFunction χ) {M : ℝ} (_hM : 0 ≤ M) :
    ∃ C > 0, ∀ α > 0, ∀ t ∈ Icc 0 M, (α / (t + α)) * extZero χ t ≤ C * χ α := by
  obtain ⟨hidx, t₀, ht₀, hmono⟩ := hχ
  set T := max M t₀
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀ (le_max_right M t₀)
  set C := max 1 (χ T / χ t₀)
  have hC_ge_one : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
  refine ⟨C, hC_pos, fun α hα t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [extZero_zero, mul_zero]
    exact mul_nonneg hC_pos.le (hidx.nonneg hα)
  rw [extZero_of_pos χ ht_pos]
  have htT : t ≤ T := ht.2.trans (le_max_left M t₀)
  have hfrac_le_one : α / (t + α) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rcases le_or_gt t α with htα | hαt
  · calc
      (α / (t + α)) * χ t ≤ 1 * χ α :=
        mul_le_mul hfrac_le_one (hidx.monotoneOn ht_pos hα htα) (hidx.nonneg ht_pos) zero_le_one
      _ = χ α := one_mul _
      _ ≤ C * χ α := le_mul_of_one_le_left (hidx.nonneg hα) hC_ge_one
  · have hfrac_le : α / (t + α) ≤ α / t :=
      div_le_div_of_nonneg_left hα.le ht_pos (by linarith)
    rcases le_or_gt t t₀ with htt₀ | ht₀t
    · have hsub_le : α / χ α ≤ t / χ t :=
        hmono ⟨hα, hαt.le.trans htt₀⟩ ⟨ht_pos, htt₀⟩ hαt.le
      have hχ_le : (α / t) * χ t ≤ χ α := by
        have h1 : α * χ t ≤ t * χ α :=
          (div_le_div_iff₀ (hidx.pos hα) (hidx.pos ht_pos)).mp hsub_le
        exact (div_mul_eq_mul_div α t (χ t)).trans_le ((div_le_iff₀ ht_pos).mpr (by linarith))
      calc
        (α / (t + α)) * χ t ≤ (α / t) * χ t :=
          mul_le_mul_of_nonneg_right hfrac_le (hidx.nonneg ht_pos)
        _ ≤ χ α := hχ_le
        _ ≤ C * χ α := le_mul_of_one_le_left (hidx.nonneg hα) hC_ge_one
    · rcases le_or_gt α t₀ with hαt₀ | ht₀α
      · have hsub_le : α / χ α ≤ t₀ / χ t₀ :=
          hmono ⟨hα, hαt₀⟩ ⟨ht₀, le_rfl⟩ hαt₀
        have hα_div : α / t₀ ≤ χ α / χ t₀ := by
          have h1 : α * χ t₀ ≤ t₀ * χ α :=
            (div_le_div_iff₀ (hidx.pos hα) (hidx.pos ht₀)).mp hsub_le
          exact (div_le_div_iff₀ ht₀ (hidx.pos ht₀)).mpr (by linarith)
        calc
          (α / (t + α)) * χ t ≤ (α / t) * χ T :=
            mul_le_mul hfrac_le (hidx.monotoneOn ht_pos hT_pos htT)
              (hidx.nonneg ht_pos) (div_nonneg hα.le ht_pos.le)
          _ ≤ (α / t₀) * χ T :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hα.le ht₀ ht₀t.le) (hidx.nonneg hT_pos)
          _ ≤ (χ α / χ t₀) * χ T :=
            mul_le_mul_of_nonneg_right hα_div (hidx.nonneg hT_pos)
          _ = (χ T / χ t₀) * χ α := by ring
          _ ≤ C * χ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (hidx.nonneg hα)
      · have hχt₀_le : χ t₀ ≤ χ α := hidx.monotoneOn ht₀ hα ht₀α.le
        calc
          (α / (t + α)) * χ t ≤ 1 * χ T :=
            mul_le_mul hfrac_le_one (hidx.monotoneOn ht_pos hT_pos htT)
              (hidx.nonneg ht_pos) zero_le_one
          _ = (χ T / χ t₀) * χ t₀ := by
            rw [one_mul, div_mul_cancel₀ _ (hidx.pos ht₀).ne']
          _ ≤ (χ T / χ t₀) * χ α :=
            mul_le_mul_of_nonneg_left hχt₀_le
              (div_nonneg (hidx.nonneg hT_pos) (hidx.nonneg ht₀))
          _ ≤ C * χ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (hidx.nonneg hα)

/-- Pointwise spectral-filter qualification bound: if `a > 0`, `ψ` is an index function with
`ψ ^ (2 * a + 2)` sub-linear, `0 ≤ θ ≤ (2 * a + 1) / (2 * a + 2)`, and `M ≥ 0`, there exists
`C > 0` such that `α ^ (1 - θ) * (t ^ θ * (t + α)⁻¹ * extZero ψ t) ≤ C * ψ α` for all `α > 0`
and `t ∈ [0, M]`. -/
theorem qualification_rpow_mul_bound {ψ : ℝ → ℝ} {a θ M : ℝ}
    (ha : 0 < a) (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (2 * a + 1) / (2 * a + 2)) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ α > 0, ∀ t ∈ Icc 0 M,
      α ^ (1 - θ) * (t ^ θ * (t + α)⁻¹ * extZero ψ t) ≤ C * ψ α := by
  obtain ⟨C, hC_pos, hC⟩ :=
    (hsub.rpow_mul_of_rpow_sublinear ha hψ hθ0 hθ1).qualification_bound hM
  refine ⟨C, hC_pos, fun α hα t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [extZero_zero, mul_zero]
    exact mul_nonneg hC_pos.le (hψ.nonneg hα)
  have hqual := hC α hα t ht
  rw [extZero_of_pos _ ht_pos] at hqual
  rw [extZero_of_pos ψ ht_pos]
  have hα_pow : 0 < α ^ θ := Real.rpow_pos_of_pos hα θ
  have hmul := mul_le_mul_of_nonneg_left hqual (inv_nonneg.mpr hα_pow.le)
  have hlhs : (α ^ θ)⁻¹ * (α / (t + α) * (t ^ θ * ψ t)) =
      α ^ (1 - θ) * (t ^ θ * (t + α)⁻¹ * ψ t) := by
    have hsplit : α ^ (1 - θ) = (α ^ θ)⁻¹ * α := by
      rw [sub_eq_neg_add, Real.rpow_add hα, Real.rpow_neg hα.le, Real.rpow_one]
    rw [hsplit]
    ring
  have hrhs : (α ^ θ)⁻¹ * (C * (α ^ θ * ψ α)) = C * ψ α := by
    calc
      (α ^ θ)⁻¹ * (C * (α ^ θ * ψ α)) = C * ((α ^ θ)⁻¹ * α ^ θ) * ψ α := by ring
      _ = C * ψ α := by rw [inv_mul_cancel₀ hα_pow.ne', mul_one]
  rwa [hlhs, hrhs] at hmul

/-! ### Noise amplification function -/

/-- Power-type noise amplification index function `λ(α) = α ^ κ / K₂`. -/
noncomputable def noiseLambda (K₂ κ α : ℝ) : ℝ :=
  α ^ κ / K₂

theorem noiseLambda_def (K₂ κ α : ℝ) : noiseLambda K₂ κ α = α ^ κ / K₂ :=
  rfl

/-- Positivity of `noiseLambda K₂ κ α` for `K₂ > 0` and `α > 0`. -/
theorem noiseLambda_pos {K₂ α : ℝ} (hK₂ : 0 < K₂) (κ : ℝ) (hα : 0 < α) :
    0 < noiseLambda K₂ κ α :=
  div_pos (Real.rpow_pos_of_pos hα κ) hK₂

/-- Nonnegativity of `noiseLambda K₂ κ α` for `K₂ > 0` and `α ≥ 0`. -/
theorem noiseLambda_nonneg {K₂ α : ℝ} (hK₂ : 0 < K₂) (κ : ℝ) (hα : 0 ≤ α) :
    0 ≤ noiseLambda K₂ κ α :=
  div_nonneg (Real.rpow_nonneg hα κ) hK₂.le

/-- Multiplicative homogeneity of `noiseLambda`: `λ(c * α) = c ^ κ * λ(α)` for `c, α ≥ 0`. -/
theorem noiseLambda_mul {K₂ κ c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) :
    noiseLambda K₂ κ (c * α) = c ^ κ * noiseLambda K₂ κ α := by
  rw [noiseLambda, noiseLambda, Real.mul_rpow hc hα, mul_div_assoc]

/-- `noiseLambda K₂ κ` is an index function whenever `K₂ > 0` and `κ > 0`. -/
theorem isIndexFunction_noiseLambda {K₂ κ : ℝ} (hK₂ : 0 < K₂) (hκ : 0 < κ) :
    IsIndexFunction (noiseLambda K₂ κ) := by
  refine ⟨fun α hα ↦ noiseLambda_pos hK₂ κ hα,
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hκ.le).div_const K₂,
    fun x hx y _ hxy ↦ div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (mem_Ioi.mp hx).le hxy hκ.le) hK₂.le, ?_⟩
  have h0 : Tendsto (fun α : ℝ ↦ α ^ κ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hκ.ne'] using
      (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun α : ℝ ↦ α ^ κ / K₂) (𝓝[>] 0) (𝓝 0)
  simpa only [zero_div] using h0.div_const K₂

/-- Explicit identity `δ / noiseLambda K₂ κ α = K₂ * δ * α ^ (-κ)` for `α > 0`. -/
theorem div_noiseLambda_eq {K₂ κ δ α : ℝ} (hα : 0 < α) :
    δ / noiseLambda K₂ κ α = K₂ * δ * α ^ (-κ) := by
  rw [noiseLambda, div_div_eq_mul_div, Real.rpow_neg hα.le, div_eq_mul_inv]
  ring

/-! ### Power-type (Hölder) and logarithmic smoothness index functions -/

/-- Power-type index function `t ↦ t ^ p` on `(0, ∞)` (extended by `0` on `(-∞, 0]`). -/
noncomputable def powerIndex (p t : ℝ) : ℝ :=
  if 0 < t then t ^ p else 0

theorem powerIndex_def (p t : ℝ) : powerIndex p t = if 0 < t then t ^ p else 0 :=
  rfl

@[simp, grind =]
theorem powerIndex_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) : powerIndex p t = t ^ p :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp, grind =]
theorem powerIndex_of_nonpos (p : ℝ) {t : ℝ} (ht : t ≤ 0) : powerIndex p t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

@[simp]
theorem extZero_powerIndex (p : ℝ) : extZero (powerIndex p) = powerIndex p := by
  ext t
  by_cases ht : 0 < t
  · rw [extZero_of_pos _ ht]
  · rw [extZero_of_nonpos _ (not_lt.mp ht), powerIndex_of_nonpos _ (not_lt.mp ht)]

/-- `powerIndex p` is an index function for every `p > 0`. -/
theorem isIndexFunction_powerIndex {p : ℝ} (hp : 0 < p) : IsIndexFunction (powerIndex p) := by
  refine ⟨fun t ht ↦ by rw [powerIndex_of_pos p ht]; exact Real.rpow_pos_of_pos ht p,
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le).congr fun _ ht ↦ powerIndex_of_pos p ht,
    fun x hx y hy hxy ↦ ?_, ?_⟩
  · rw [powerIndex_of_pos p hx, powerIndex_of_pos p hy]
    exact Real.rpow_le_rpow (mem_Ioi.mp hx).le hxy hp.le
  · have h0 : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne'] using
        (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
    exact h0.congr' (eventually_nhdsWithin_iff.mpr <|
      Eventually.of_forall fun t ht ↦ (powerIndex_of_pos p ht).symm)

/-- `powerIndex p` is sub-linear whenever `0 < p ≤ 1`. -/
theorem isSublinearIndexFunction_powerIndex {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsSublinearIndexFunction (powerIndex p) := by
  refine ⟨isIndexFunction_powerIndex hp0, 1, zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  rw [powerIndex_of_pos p hx.1, powerIndex_of_pos p hy.1]
  have hqx : x / x ^ p = x ^ (1 - p) := by
    simpa only [Real.rpow_one] using (Real.rpow_sub hx.1 1 p).symm
  have hqy : y / y ^ p = y ^ (1 - p) := by
    simpa only [Real.rpow_one] using (Real.rpow_sub hy.1 1 p).symm
  rw [hqx, hqy]
  exact Real.rpow_le_rpow hx.1.le hxy (sub_nonneg.mpr hp1)

/-- Sharpness benchmark for sub-linearity: for `p > 1`, `powerIndex p` is an index function that is
not sub-linear on any interval `(0, t₀]`. -/
theorem not_isSublinearIndexFunction_powerIndex_of_one_lt {p : ℝ} (hp : 1 < p) :
    ¬ IsSublinearIndexFunction (powerIndex p) := by
  rintro ⟨_, t₀, ht₀, hmono⟩
  set x := t₀ / 2
  have hx : x ∈ Ioc 0 t₀ := ⟨half_pos ht₀, half_le_self ht₀.le⟩
  have hy : t₀ ∈ Ioc 0 t₀ := ⟨ht₀, le_rfl⟩
  have hle : x / powerIndex p x ≤ t₀ / powerIndex p t₀ := hmono hx hy (half_le_self ht₀.le)
  rw [powerIndex_of_pos p hx.1, powerIndex_of_pos p ht₀] at hle
  have hqx : x / x ^ p = x ^ (1 - p) := by
    simpa only [Real.rpow_one] using (Real.rpow_sub hx.1 1 p).symm
  have hqy : t₀ / t₀ ^ p = t₀ ^ (1 - p) := by
    simpa only [Real.rpow_one] using (Real.rpow_sub ht₀ 1 p).symm
  rw [hqx, hqy] at hle
  have hgt : t₀ ^ (1 - p) < x ^ (1 - p) :=
    Real.rpow_lt_rpow_of_neg hx.1 (half_lt_self ht₀) (sub_neg.mpr hp)
  exact not_lt_of_ge hle hgt

/-- For `a > 0` and `0 < p ≤ 1`, `ψ = powerIndex (p / (2 * a + 2))` satisfies
`IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2))`. -/
theorem isSublinearIndexFunction_powerIndex_oversmoothing {a p : ℝ}
    (ha : 0 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsSublinearIndexFunction (fun t ↦ (powerIndex (p / (2 * a + 2)) t) ^ (2 * a + 2)) := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  refine (isSublinearIndexFunction_powerIndex hp0 hp1).congr fun t ht ↦ ?_
  rw [powerIndex_of_pos _ ht, powerIndex_of_pos _ ht, ← Real.rpow_mul ht.le,
    div_mul_cancel₀ p h2a2.ne']

/-- Logarithmic low-order smoothness index function `ψ(t) = K * (log(1 / t)) ^ (-μ)` for
`0 < t ≤ e⁻¹`, continuously extended by `K` for `t > e⁻¹` and `0` for `t ≤ 0`. -/
noncomputable def logIndex (K μ t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ Real.exp (-1) then K * (Real.log (1 / t)) ^ (-μ)
  else K

theorem logIndex_def (K μ t : ℝ) :
    logIndex K μ t =
      if t ≤ 0 then 0
      else if t ≤ Real.exp (-1) then K * (Real.log (1 / t)) ^ (-μ)
      else K :=
  rfl

@[simp, grind =]
theorem logIndex_of_nonpos (K μ : ℝ) {t : ℝ} (ht : t ≤ 0) : logIndex K μ t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem logIndex_of_mem_Ioc (K μ : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 (Real.exp (-1))) :
    logIndex K μ t = K * (Real.log (1 / t)) ^ (-μ) := by
  rw [logIndex, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1),
    ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

theorem logIndex_of_exp_neg_one_lt (K μ : ℝ) {t : ℝ} (ht : Real.exp (-1) < t) :
    logIndex K μ t = K := by
  have ht0 : ¬ t ≤ 0 := not_le.mpr ((Real.exp_pos (-1)).trans ht)
  rw [logIndex, ite_eq_right_iff.mpr fun h ↦ absurd h ht0,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

@[simp]
theorem logIndex_exp_neg_one (K μ : ℝ) : logIndex K μ (Real.exp (-1)) = K := by
  rw [logIndex_of_mem_Ioc K μ ⟨Real.exp_pos (-1), le_rfl⟩, one_div, ← Real.exp_neg, neg_neg,
    Real.log_exp, Real.one_rpow, mul_one]

@[simp]
theorem extZero_logIndex (K μ : ℝ) : extZero (logIndex K μ) = logIndex K μ := by
  ext t
  by_cases ht : 0 < t
  · rw [extZero_of_pos _ ht]
  · rw [extZero_of_nonpos _ (not_lt.mp ht), logIndex_of_nonpos _ _ (not_lt.mp ht)]

private lemma one_le_log_one_div_of_le_exp_neg_one {t : ℝ} (ht0 : 0 < t)
    (hte : t ≤ Real.exp (-1)) : 1 ≤ Real.log (1 / t) := by
  have hexp : Real.exp 1 ≤ 1 / t := by
    rw [le_div_iff₀ ht0]
    have hmul := mul_le_mul_of_nonneg_left hte (Real.exp_pos 1).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp

private lemma logIndex_eq_max_on_Ioi (K μ : ℝ) {t : ℝ} (ht : 0 < t) :
    logIndex K μ t = K * (max 1 (Real.log (1 / t))) ^ (-μ) := by
  rcases le_or_gt t (Real.exp (-1)) with hle | hgt
  · rw [logIndex_of_mem_Ioc K μ ⟨ht, hle⟩,
      max_eq_right (one_le_log_one_div_of_le_exp_neg_one ht hle)]
  · have hlt : Real.log (1 / t) < 1 := by
      have hdiv : 1 / t < Real.exp 1 := by
        rw [div_lt_iff₀ ht]
        have hmul := mul_lt_mul_of_pos_left hgt (Real.exp_pos 1)
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      simpa only [Real.log_exp] using Real.log_lt_log (div_pos zero_lt_one ht) hdiv
    rw [logIndex_of_exp_neg_one_lt K μ hgt, max_eq_left hlt.le, Real.one_rpow, mul_one]

/-- `logIndex K μ` is an index function for all `K > 0` and `μ > 0`. -/
theorem isIndexFunction_logIndex {K μ : ℝ} (hK : 0 < K) (hμ : 0 < μ) :
    IsIndexFunction (logIndex K μ) := by
  refine ⟨fun t ht ↦ ?_, ?_, ?_, ?_⟩
  · rw [logIndex_eq_max_on_Ioi K μ ht]
    exact mul_pos hK (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) (-μ))
  · have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (1 / t)) (Ioi 0) :=
      ContinuousOn.log (continuousOn_const.div continuousOn_id fun _ ht ↦ (mem_Ioi.mp ht).ne')
        fun _ ht ↦ (div_pos zero_lt_one ht).ne'
    have hmax_cont : ContinuousOn (fun t : ℝ ↦ max (1 : ℝ) (Real.log (1 / t))) (Ioi 0) :=
      continuousOn_const.sup hlog_cont
    exact (continuousOn_const.mul (ContinuousOn.rpow_const hmax_cont fun _ _ ↦
      Or.inl (zero_lt_one.trans_le (le_max_left _ _)).ne')).congr
      fun t ht ↦ logIndex_eq_max_on_Ioi K μ ht
  · intro x hx y hy hxy
    rw [logIndex_eq_max_on_Ioi K μ hx, logIndex_eq_max_on_Ioi K μ hy]
    have hlog : Real.log (1 / y) ≤ Real.log (1 / x) :=
      Real.log_le_log (div_pos zero_lt_one hy) (one_div_le_one_div_of_le hx hxy)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (le_max_left _ _))
        (max_le_max_left 1 hlog) (neg_nonpos.mpr hμ.le)) hK.le
  · have hinv : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 / t)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hinv
    have hrpow0 : Tendsto (fun t : ℝ ↦ (Real.log (1 / t)) ^ (-μ)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop hμ).comp hlog
    have hrpow : Tendsto (fun t : ℝ ↦ K * (Real.log (1 / t)) ^ (-μ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using hrpow0.const_mul K
    refine hrpow.congr' (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [Iio_mem_nhds (Real.exp_pos (-1))] with t hte ht0
    exact (logIndex_of_mem_Ioc K μ ⟨ht0, hte.le⟩).symm

/-- For every `a > 0`, `K > 0`, and `μ > 0`, `t ↦ (logIndex K μ t) ^ (2 * a + 2)` is a sub-linear
index function. -/
theorem isSublinearIndexFunction_logIndex_rpow {a K μ : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hμ : 0 < μ) :
    IsSublinearIndexFunction (fun t ↦ (logIndex K μ t) ^ (2 * a + 2)) := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  set q := μ * (2 * a + 2)
  have hq : 0 < q := mul_pos hμ h2a2
  set t₀ := min (Real.exp (-1)) (Real.exp (-q))
  have ht₀ : 0 < t₀ := lt_min (Real.exp_pos (-1)) (Real.exp_pos (-q))
  refine ⟨(isIndexFunction_logIndex hK hμ).rpow h2a2, t₀, ht₀, ?_⟩
  have hq_le (t : ℝ) (ht : t ∈ Ioc 0 t₀) : max 1 q ≤ -Real.log t := by
    have h1 : 1 ≤ -Real.log t := by
      have h := one_le_log_one_div_of_le_exp_neg_one ht.1 (ht.2.trans (min_le_left _ _))
      rwa [one_div, Real.log_inv] at h
    have h2 : q ≤ -Real.log t := by
      have hle : Real.log t ≤ -q := by
        simpa only [Real.log_exp] using
          Real.log_le_log ht.1 (ht.2.trans (min_le_right _ _))
      linarith
    exact max_le h1 h2
  set g : ℝ → ℝ := fun t ↦ t * (-Real.log t) ^ q
  have hg_mono : MonotoneOn g (Ioc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 t₀) ?_ ?_ fun t ht ↦ ?_
    · refine continuousOn_id.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hq.le)
      exact (Real.continuousOn_log.mono fun t (ht : t ∈ Ioc 0 t₀) ↦ ht.1.ne').neg
    · intro t ht
      have ht_ioo : t ∈ Ioo 0 t₀ := by rwa [interior_Ioc] at ht
      have hlog_pos : 0 < -Real.log t :=
        (lt_of_lt_of_le zero_lt_one (le_max_left 1 q)).trans_le (hq_le t ⟨ht_ioo.1, ht_ioo.2.le⟩)
      have hd_log : HasDerivAt (fun s ↦ -Real.log s) (-t⁻¹) t :=
        (Real.hasDerivAt_log ht_ioo.1.ne').neg
      have hd_pow : HasDerivAt (fun s ↦ (-Real.log s) ^ q)
          (-t⁻¹ * q * (-Real.log t) ^ (q - 1)) t :=
        hd_log.rpow_const (Or.inl hlog_pos.ne')
      exact ((hasDerivAt_id' t).mul hd_pow).differentiableAt.differentiableWithinAt
    · have ht_ioo : t ∈ Ioo 0 t₀ := by rwa [interior_Ioc] at ht
      have hlog_ge : q ≤ -Real.log t :=
        (le_max_right 1 q).trans (hq_le t ⟨ht_ioo.1, ht_ioo.2.le⟩)
      have hlog_pos : 0 < -Real.log t := hq.trans_le hlog_ge
      have hd_log : HasDerivAt (fun s ↦ -Real.log s) (-t⁻¹) t :=
        (Real.hasDerivAt_log ht_ioo.1.ne').neg
      have hd_pow : HasDerivAt (fun s ↦ (-Real.log s) ^ q)
          (-t⁻¹ * q * (-Real.log t) ^ (q - 1)) t :=
        hd_log.rpow_const (Or.inl hlog_pos.ne')
      have hd : HasDerivAt g
          (1 * (-Real.log t) ^ q + t * (-t⁻¹ * q * (-Real.log t) ^ (q - 1))) t :=
        (hasDerivAt_id' t).mul hd_pow
      rw [hd.deriv]
      have hsimp : 1 * (-Real.log t) ^ q + t * (-t⁻¹ * q * (-Real.log t) ^ (q - 1)) =
          (-Real.log t) ^ (q - 1) * (-Real.log t - q) := by
        have hpow : (-Real.log t) ^ q = (-Real.log t) ^ (q - 1) * (-Real.log t) := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_one]
        have ht_cancel : t * (-t⁻¹ * q * (-Real.log t) ^ (q - 1)) =
            -q * (-Real.log t) ^ (q - 1) := by
          calc
            t * (-t⁻¹ * q * (-Real.log t) ^ (q - 1))
                = -(t * t⁻¹) * (q * (-Real.log t) ^ (q - 1)) := by ring
            _ = -q * (-Real.log t) ^ (q - 1) := by
                rw [mul_inv_cancel₀ ht_ioo.1.ne']
                ring
        rw [hpow, ht_cancel]
        ring
      rw [hsimp]
      exact mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (sub_nonneg.mpr hlog_ge)
  have hform (t : ℝ) (ht : t ∈ Ioc 0 t₀) :
      t / (logIndex K μ t) ^ (2 * a + 2) = (K ^ (2 * a + 2))⁻¹ * g t := by
    have hte : t ≤ Real.exp (-1) := ht.2.trans (min_le_left _ _)
    have hlog_pos : 0 < -Real.log t :=
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 q)).trans_le (hq_le t ht)
    rw [logIndex_of_mem_Ioc K μ ⟨ht.1, hte⟩, one_div, Real.log_inv,
      Real.mul_rpow hK.le (Real.rpow_nonneg hlog_pos.le _),
      ← Real.rpow_mul hlog_pos.le, show -μ * (2 * a + 2) = -q by ring,
      Real.rpow_neg hlog_pos.le, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  intro x hx y hy hxy
  dsimp only
  rw [hform x hx, hform y hy]
  exact mul_le_mul_of_nonneg_left (hg_mono hx hy hxy)
    (inv_nonneg.mpr (Real.rpow_nonneg hK.le _))

end Papers.arxiv_2012_11216
