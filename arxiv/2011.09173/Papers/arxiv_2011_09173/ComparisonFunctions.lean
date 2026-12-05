module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziliang Lyu, Xiangru Xu, Yiguang Hong,
   "Small-Gain Theorem for Safety Verification of Interconnected Systems", arXiv:2011.09173
   (v1), https://arxiv.org/abs/2011.09173v1, DOI:
   https://doi.org/10.1016/j.automatica.2022.110178. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier

/-!
# Extended Class $\mathcal{K}$ / $\mathcal{K}_\infty$ Comparison Functions and Odd Extensions

Extended comparison-function predicates and order-isomorphism inverse APIs on `ℝ` for the
formalization of *Small-Gain Theorem for Safety Verification of Interconnected Systems*
(`arXiv:2011.09173v1`):

1. **Extended class $\mathcal{K}$ (`IsExtendedClassK`)**: continuous, vanishing at `0`, and
   strictly increasing on all of `ℝ`, with `_def`/`_iff`, sign/order reflection, restriction to
   `ODE.IsClassK`, and closure under composition, positive scaling, addition, and negation
   conjugation.
2. **Extended class $\mathcal{K}_\infty$ (`IsExtendedClassKInf`)**: doubly unbounded extended
   class $\mathcal{K}$ functions, with `orderIso : ℝ ≃o ℝ`, `homeomorph : ℝ ≃ₜ ℝ`, inverse
   identities, inverse closure (`symm_isExtendedClassKInf`), and algebraic closure laws.
3. **Odd extensions (`oddExtension`)**: symmetric extension from `[0, ∞)` to `ℝ` preserving
   `IsExtendedClassK`, `IsExtendedClassKInf`, and oddness of the inverse order isomorphism.

## Source correspondence (`arXiv:2011.09173v1`,
`main-source-arxiv.tex`)

- Section II preliminaries (extended class $\mathcal{K}$, class $\mathcal{K}_\infty$, and symmetric
  odd extensions used in Theorem 1, Lemma 4, and Theorem 2): `IsExtendedClassK`,
  `IsExtendedClassKInf`, `oddExtension`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2011_09173

/-! ## 1. Extended Class $\mathcal{K}$ and $\mathcal{K}_\infty$ Comparison Functions -/

section ExtendedComparisonFunctions

/-- Extended class $\mathcal{K}$: continuous on `ℝ`, vanishing at `0`, and strictly increasing on
`ℝ`. -/
@[expose] def IsExtendedClassK (γ : ℝ → ℝ) : Prop :=
  Continuous γ ∧ γ 0 = 0 ∧ StrictMono γ

/-- Definitional equality for `IsExtendedClassK`. -/
theorem isExtendedClassK_def (γ : ℝ → ℝ) :
    IsExtendedClassK γ = (Continuous γ ∧ γ 0 = 0 ∧ StrictMono γ) := rfl

/-- Unfolding equivalence for `IsExtendedClassK`. -/
@[simp, grind =]
theorem isExtendedClassK_iff {γ : ℝ → ℝ} :
    IsExtendedClassK γ ↔ Continuous γ ∧ γ 0 = 0 ∧ StrictMono γ := Iff.rfl

/-- Extended class $\mathcal{K}_\infty$: extended class $\mathcal{K}$ diverging to `+∞` at `+∞`
and `-∞` at `-∞`. -/
@[expose] def IsExtendedClassKInf (γ : ℝ → ℝ) : Prop :=
  IsExtendedClassK γ ∧ Tendsto γ atTop atTop ∧ Tendsto γ atBot atBot

/-- Definitional equality for `IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_def (γ : ℝ → ℝ) :
    IsExtendedClassKInf γ =
      (IsExtendedClassK γ ∧ Tendsto γ atTop atTop ∧ Tendsto γ atBot atBot) := rfl

/-- Unfolding equivalence for `IsExtendedClassKInf`. -/
@[simp, grind =]
theorem isExtendedClassKInf_iff {γ : ℝ → ℝ} :
    IsExtendedClassKInf γ ↔
      (Continuous γ ∧ γ 0 = 0 ∧ StrictMono γ) ∧
        Tendsto γ atTop atTop ∧ Tendsto γ atBot atBot := Iff.rfl

namespace IsExtendedClassK

variable {γ γ₁ γ₂ : ℝ → ℝ}

/-- Continuity of an extended class-$\mathcal{K}$ function. -/
theorem continuous (h : IsExtendedClassK γ) : Continuous γ := h.1

/-- An extended class-$\mathcal{K}$ function maps `0` to `0`. -/
theorem map_zero (h : IsExtendedClassK γ) : γ 0 = 0 := h.2.1

/-- Strict monotonicity of an extended class-$\mathcal{K}$ function. -/
theorem strictMono (h : IsExtendedClassK γ) : StrictMono γ := h.2.2

/-- Monotonicity of an extended class-$\mathcal{K}$ function. -/
theorem monotone (h : IsExtendedClassK γ) : Monotone γ := h.strictMono.monotone

/-- Positivity on `(0, ∞)` for an extended class-$\mathcal{K}$ function. -/
theorem pos_of_pos (h : IsExtendedClassK γ) {r : ℝ} (hr : 0 < r) : 0 < γ r :=
  h.map_zero ▸ h.strictMono hr

/-- Negativity on `(-∞, 0)` for an extended class-$\mathcal{K}$ function. -/
theorem neg_of_neg (h : IsExtendedClassK γ) {r : ℝ} (hr : r < 0) : γ r < 0 :=
  h.map_zero ▸ h.strictMono hr

/-- Nonnegativity on `[0, ∞)` for an extended class-$\mathcal{K}$ function. -/
theorem nonneg_of_nonneg (h : IsExtendedClassK γ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ γ r :=
  h.map_zero ▸ h.monotone hr

/-- Nonpositivity on `(-∞, 0]` for an extended class-$\mathcal{K}$ function. -/
theorem nonpos_of_nonpos (h : IsExtendedClassK γ) {r : ℝ} (hr : r ≤ 0) : γ r ≤ 0 :=
  h.map_zero ▸ h.monotone hr

/-- Strict order reflection for an extended class-$\mathcal{K}$ function. -/
theorem lt_iff_lt (h : IsExtendedClassK γ) {r₁ r₂ : ℝ} : γ r₁ < γ r₂ ↔ r₁ < r₂ :=
  h.strictMono.lt_iff_lt

/-- Order reflection for an extended class-$\mathcal{K}$ function. -/
theorem le_iff_le (h : IsExtendedClassK γ) {r₁ r₂ : ℝ} : γ r₁ ≤ γ r₂ ↔ r₁ ≤ r₂ :=
  h.strictMono.le_iff_le

/-- Restriction of an extended class-$\mathcal{K}$ function to `[0, ∞)` is class $\mathcal{K}$. -/
theorem isClassK (h : IsExtendedClassK γ) : ODE.IsClassK γ :=
  ⟨h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩

/-- Extended class $\mathcal{K}$ is closed under composition. -/
theorem comp (h₁ : IsExtendedClassK γ₁) (h₂ : IsExtendedClassK γ₂) :
    IsExtendedClassK (γ₁ ∘ γ₂) :=
  ⟨h₁.continuous.comp h₂.continuous, by simp [h₂.map_zero, h₁.map_zero],
    h₁.strictMono.comp h₂.strictMono⟩

/-- Extended class $\mathcal{K}$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsExtendedClassK γ) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassK (fun r ↦ c * γ r) :=
  ⟨continuous_const.mul h.continuous, by simp [h.map_zero],
    fun _ _ hab ↦ mul_lt_mul_of_pos_left (h.strictMono hab) hc⟩

/-- Extended class $\mathcal{K}$ is closed under pointwise addition. -/
theorem add (h₁ : IsExtendedClassK γ₁) (h₂ : IsExtendedClassK γ₂) :
    IsExtendedClassK (fun r ↦ γ₁ r + γ₂ r) :=
  ⟨h₁.continuous.add h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    h₁.strictMono.add h₂.strictMono⟩

/-- Conjugation by negation `r ↦ -γ (-r)` preserves extended class $\mathcal{K}$. -/
theorem neg_conj (h : IsExtendedClassK γ) : IsExtendedClassK (fun r ↦ -γ (-r)) :=
  ⟨(h.continuous.comp continuous_neg).neg, by simp [h.map_zero],
    fun _ _ hab ↦ neg_lt_neg (h.strictMono (neg_lt_neg hab))⟩

end IsExtendedClassK

/-- The identity belongs to extended class $\mathcal{K}$. -/
theorem isExtendedClassK_id : IsExtendedClassK (id : ℝ → ℝ) :=
  ⟨continuous_id, rfl, strictMono_id⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to extended class $\mathcal{K}$. -/
theorem isExtendedClassK_mul_left {c : ℝ} (hc : 0 < c) : IsExtendedClassK (fun r ↦ c * r) :=
  isExtendedClassK_id.const_mul hc

/-- Odd positive powers `r ↦ r ^ n` (`Odd n`) belong to extended class $\mathcal{K}$. -/
theorem isExtendedClassK_odd_pow {n : ℕ} (hn : Odd n) : IsExtendedClassK (fun r : ℝ ↦ r ^ n) :=
  ⟨continuous_pow n, zero_pow hn.pos.ne', hn.strictMono_pow⟩

namespace IsExtendedClassKInf

variable {γ γ₁ γ₂ : ℝ → ℝ}

/-- Underlying extended class-$\mathcal{K}$ property. -/
theorem isExtendedClassK (h : IsExtendedClassKInf γ) : IsExtendedClassK γ := h.1

/-- Divergence to `+∞` at `+∞`. -/
theorem tendsto_atTop (h : IsExtendedClassKInf γ) : Tendsto γ atTop atTop := h.2.1

/-- Divergence to `-∞` at `-∞`. -/
theorem tendsto_atBot (h : IsExtendedClassKInf γ) : Tendsto γ atBot atBot := h.2.2

/-- Restriction of an extended class-$\mathcal{K}_\infty$ function to `[0, ∞)` is class
$\mathcal{K}_\infty$. -/
theorem isClassKInf (h : IsExtendedClassKInf γ) : ODE.IsClassKInf γ :=
  ⟨h.isExtendedClassK.isClassK, h.tendsto_atTop⟩

/-- Every extended class-$\mathcal{K}_\infty$ function is surjective onto `ℝ`. -/
theorem surjective (h : IsExtendedClassKInf γ) : Function.Surjective γ := fun y ↦ by
  obtain ⟨a, ha⟩ := (h.tendsto_atBot.eventually_le_atBot y).exists
  obtain ⟨b, hb⟩ := (h.tendsto_atTop.eventually_ge_atTop y).exists
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (le_max_left a b)
    h.isExtendedClassK.continuous.continuousOn
    ⟨ha, hb.trans (h.isExtendedClassK.monotone (le_max_right a b))⟩
  exact ⟨x, hx⟩

/-- Order isomorphism `ℝ ≃o ℝ` associated with an extended class-$\mathcal{K}_\infty$ function. -/
@[expose] noncomputable def orderIso (h : IsExtendedClassKInf γ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective γ h.isExtendedClassK.strictMono h.surjective

/-- Homeomorphism `ℝ ≃ₜ ℝ` associated with an extended class-$\mathcal{K}_\infty$ function. -/
@[expose] noncomputable def homeomorph (h : IsExtendedClassKInf γ) : ℝ ≃ₜ ℝ :=
  h.orderIso.toHomeomorph

/-- Evaluation of `IsExtendedClassKInf.orderIso`. -/
@[simp] theorem orderIso_apply (h : IsExtendedClassKInf γ) (x : ℝ) : h.orderIso x = γ x := rfl

/-- Evaluation of `IsExtendedClassKInf.homeomorph`. -/
@[simp] theorem homeomorph_apply (h : IsExtendedClassKInf γ) (x : ℝ) :
    h.homeomorph x = γ x := rfl

/-- Inverse evaluation of `IsExtendedClassKInf.homeomorph`. -/
@[simp] theorem homeomorph_symm_apply (h : IsExtendedClassKInf γ) (y : ℝ) :
    h.homeomorph.symm y = h.orderIso.symm y := rfl

/-- Right-inverse identity `h.orderIso (h.orderIso.symm y) = y`. -/
theorem apply_symm_apply (h : IsExtendedClassKInf γ) (y : ℝ) :
    h.orderIso (h.orderIso.symm y) = y := h.orderIso.apply_symm_apply y

/-- Right-inverse evaluation `γ (h.orderIso.symm y) = y`. -/
theorem coe_apply_symm_apply (h : IsExtendedClassKInf γ) (y : ℝ) :
    γ (h.orderIso.symm y) = y := h.orderIso.apply_symm_apply y

/-- Left-inverse identity `h.orderIso.symm (γ x) = x`. -/
@[simp] theorem symm_apply_apply (h : IsExtendedClassKInf γ) (x : ℝ) :
    h.orderIso.symm (γ x) = x := h.orderIso.symm_apply_apply x

/-- The inverse of an extended class-$\mathcal{K}_\infty$ function maps `0` to `0`. -/
@[simp] theorem symm_zero (h : IsExtendedClassKInf γ) : h.orderIso.symm 0 = 0 := by
  simpa only [h.isExtendedClassK.map_zero] using h.symm_apply_apply 0

/-- The inverse of an extended class-$\mathcal{K}_\infty$ function belongs to extended class
$\mathcal{K}_\infty$. -/
theorem symm_isExtendedClassKInf (h : IsExtendedClassKInf γ) :
    IsExtendedClassKInf h.orderIso.symm := by
  refine ⟨⟨h.homeomorph.continuous_symm, h.symm_zero, h.orderIso.symm.strictMono⟩, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨γ b, fun y hy ↦ ?_⟩
    simpa only [h.symm_apply_apply b] using h.orderIso.symm.monotone hy
  · refine tendsto_atBot_atBot.mpr fun b ↦ ⟨γ b, fun y hy ↦ ?_⟩
    simpa only [h.symm_apply_apply b] using h.orderIso.symm.monotone hy

/-- Extended class $\mathcal{K}_\infty$ is closed under composition. -/
theorem comp (h₁ : IsExtendedClassKInf γ₁) (h₂ : IsExtendedClassKInf γ₂) :
    IsExtendedClassKInf (γ₁ ∘ γ₂) :=
  ⟨h₁.isExtendedClassK.comp h₂.isExtendedClassK, h₁.tendsto_atTop.comp h₂.tendsto_atTop,
    h₁.tendsto_atBot.comp h₂.tendsto_atBot⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsExtendedClassKInf γ) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * γ r) :=
  ⟨h.isExtendedClassK.const_mul hc, Tendsto.const_mul_atTop hc h.tendsto_atTop,
    Tendsto.const_mul_atBot hc h.tendsto_atBot⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under pointwise addition. -/
theorem add (h₁ : IsExtendedClassKInf γ₁) (h₂ : IsExtendedClassKInf γ₂) :
    IsExtendedClassKInf (fun r ↦ γ₁ r + γ₂ r) := by
  refine ⟨h₁.isExtendedClassK.add h₂.isExtendedClassK, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨M₁, hM₁⟩ := tendsto_atTop_atTop.mp h₁.tendsto_atTop b
    obtain ⟨M₂, hM₂⟩ := tendsto_atTop_atTop.mp h₂.tendsto_atTop 0
    exact ⟨max M₁ M₂, fun r hr ↦
      by linarith [hM₁ r ((le_max_left M₁ M₂).trans hr), hM₂ r ((le_max_right M₁ M₂).trans hr)]⟩
  · refine tendsto_atBot_atBot.mpr fun b ↦ ?_
    obtain ⟨M₁, hM₁⟩ := tendsto_atBot_atBot.mp h₁.tendsto_atBot b
    obtain ⟨M₂, hM₂⟩ := tendsto_atBot_atBot.mp h₂.tendsto_atBot 0
    exact ⟨min M₁ M₂, fun r hr ↦
      by linarith [hM₁ r (hr.trans (min_le_left M₁ M₂)), hM₂ r (hr.trans (min_le_right M₁ M₂))]⟩

/-- Conjugation by negation `r ↦ -γ (-r)` preserves extended class $\mathcal{K}_\infty$. -/
theorem neg_conj (h : IsExtendedClassKInf γ) : IsExtendedClassKInf (fun r ↦ -γ (-r)) :=
  ⟨h.isExtendedClassK.neg_conj,
    tendsto_neg_atTop_iff.mpr (h.tendsto_atBot.comp tendsto_neg_atTop_atBot),
    tendsto_neg_atBot_iff.mpr (h.tendsto_atTop.comp tendsto_neg_atBot_atTop)⟩

end IsExtendedClassKInf

/-- The identity belongs to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_id : IsExtendedClassKInf (id : ℝ → ℝ) :=
  ⟨isExtendedClassK_id, tendsto_id, tendsto_id⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_mul_left {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * r) := isExtendedClassKInf_id.const_mul hc

/-- Odd positive powers `r ↦ r ^ n` (`Odd n`) belong to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_odd_pow {n : ℕ} (hn : Odd n) :
    IsExtendedClassKInf (fun r : ℝ ↦ r ^ n) := by
  refine ⟨isExtendedClassK_odd_pow hn, tendsto_pow_atTop hn.pos.ne', ?_⟩
  rw [← tendsto_neg_atTop_iff]
  exact (tendsto_pow_atTop hn.pos.ne').comp tendsto_neg_atBot_atTop |>.congr fun x ↦ by
    simp [hn.neg_pow]

end ExtendedComparisonFunctions

/-! ## 2. Odd Extensions of Class $\mathcal{K}$ and $\mathcal{K}_\infty$ Functions -/

section OddExtension

/-- Odd extension of a function `γ : ℝ → ℝ` from `[0, ∞)` to `ℝ`: `γ r` for `0 ≤ r` and
`-γ (-r)` for `r < 0`. -/
@[expose] noncomputable def oddExtension (γ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then γ r else -γ (-r)

/-- Definitional equality for `oddExtension`. -/
theorem oddExtension_def (γ : ℝ → ℝ) (r : ℝ) :
    oddExtension γ r = if 0 ≤ r then γ r else -γ (-r) := rfl

/-- Evaluation of `oddExtension` on `[0, ∞)`. -/
@[simp, grind =] theorem oddExtension_of_nonneg {γ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    oddExtension γ r = γ r := by
  rw [oddExtension_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Evaluation of `oddExtension` on `(-∞, 0)`. -/
@[simp, grind =] theorem oddExtension_of_neg {γ : ℝ → ℝ} {r : ℝ} (hr : r < 0) :
    oddExtension γ r = -γ (-r) := by
  rw [oddExtension_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd hr h.not_gt

/-- Oddness of `oddExtension` whenever `γ 0 = 0`. -/
theorem oddExtension_neg {γ : ℝ → ℝ} (h0 : γ 0 = 0) (r : ℝ) :
    oddExtension γ (-r) = -oddExtension γ r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [oddExtension_of_nonneg (neg_pos.mpr hr).le, oddExtension_of_neg hr, neg_neg]
  · simp [h0]
  · rw [oddExtension_of_neg (neg_neg_of_pos hr), oddExtension_of_nonneg hr.le, neg_neg]

/-- The odd extension of a class-$\mathcal{K}$ function belongs to extended class $\mathcal{K}$. -/
theorem isExtendedClassK_oddExtension {γ : ℝ → ℝ} (h : ODE.IsClassK γ) :
    IsExtendedClassK (oddExtension γ) := by
  refine ⟨?_, by simp [h.map_zero], ?_⟩
  · have hpos_cont : ContinuousOn (oddExtension γ) (Ici 0) :=
      h.continuousOn.congr fun _ hr ↦ oddExtension_of_nonneg hr
    have hneg_cont : ContinuousOn (oddExtension γ) (Iic 0) := by
      refine ContinuousOn.congr (h.continuousOn.comp continuous_neg.continuousOn
        fun _ hr ↦ neg_nonneg.mpr (mem_Iic.mp hr)).neg fun r hr ↦ ?_
      rcases eq_or_lt_of_le (mem_Iic.mp hr) with rfl | hlt
      · simp [h.map_zero]
      · exact oddExtension_of_neg hlt
    rw [← continuousOn_univ, ← Ici_union_Iic]
    exact hpos_cont.union_of_isClosed hneg_cont isClosed_Ici isClosed_Iic
  · intro a b hab
    rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
    · rw [oddExtension_of_neg ha, oddExtension_of_neg hb, neg_lt_neg_iff]
      exact h.strictMonoOn (neg_pos.mpr hb).le (neg_pos.mpr ha).le (neg_lt_neg hab)
    · rw [oddExtension_of_neg ha, oddExtension_of_nonneg hb]
      exact (neg_lt_zero.mpr (h.pos (neg_pos.mpr ha))).trans_le (h.nonneg hb)
    · linarith
    · rw [oddExtension_of_nonneg ha, oddExtension_of_nonneg hb]
      exact h.strictMonoOn ha hb hab

/-- The odd extension of a class-$\mathcal{K}_\infty$ function belongs to extended class
$\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_oddExtension {γ : ℝ → ℝ} (h : ODE.IsClassKInf γ) :
    IsExtendedClassKInf (oddExtension γ) := by
  refine ⟨isExtendedClassK_oddExtension h.isClassK, h.tendsto_atTop.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (oddExtension_of_nonneg hr).symm
  · refine (tendsto_neg_atBot_iff.mpr (h.tendsto_atTop.comp tendsto_neg_atBot_atTop)).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
    exact (oddExtension_of_neg hr).symm

/-- Oddness of the inverse order isomorphism of `isExtendedClassKInf_oddExtension`. -/
theorem oddExtension_orderIso_symm_neg {γ : ℝ → ℝ} (h : ODE.IsClassKInf γ) (r : ℝ) :
    (isExtendedClassKInf_oddExtension h).orderIso.symm (-r) =
      -(isExtendedClassKInf_oddExtension h).orderIso.symm r := by
  apply (isExtendedClassKInf_oddExtension h).isExtendedClassK.strictMono.injective
  rw [(isExtendedClassKInf_oddExtension h).coe_apply_symm_apply,
    oddExtension_neg h.isClassK.map_zero,
    (isExtendedClassKInf_oddExtension h).coe_apply_symm_apply]

end OddExtension

end Papers.arxiv_2011_09173
