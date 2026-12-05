module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nageswara Rao Vemuri, "Some solutions of
   functional equation $I(I(y,x), I(x,y))=I(x,y)$ involving fuzzy implications",
   arXiv:2012.15752 (v1), https://arxiv.org/abs/2012.15752. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15752.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Multiplicatively Generated ($g$-Generated) Fuzzy Implications and Equation (IE)

This module formalizes the analysis of $g$-generated fuzzy implications $I_g$ and the iterative
functional equation `(IE)` from Nageswara Rao Vemuri, *Some solutions of functional equation
$I(I(y,x), I(x,y))=I(x,y)$ involving fuzzy implications* (`arXiv:2012.15752v1`).

## Main declarations

- `IsGGenerator.const_mul`, `gPseudoInv_const_mul`, `gImplication_const_mul`,
  `normalizedGGenerator`, `isGGenerator_normalizedGGenerator`,
  `gImplication_normalizedGGenerator`: positive finite rescaling invariance $g \mapsto c \cdot g$
  and normalization $g_1(x) = g(x) / g(1)$ when $g(1) < \infty$.
- `lemma_g_imp_FE_1`, `lemma_g_gen_imp_g_1_FE`, `lemma_g_imp_IP_FE`,
  `example_goguen_gImplication_FE`: finiteness of $g(1)$ under `(IE)`, preservation under
  normalization, sufficiency of the identity principle `(IP)`, and the Goguen implication example.
- `hasIdentityPrinciple_gImplication_iff`, `satisfiesIE_gImplication_iff_hasIdentityPrinciple`,
  `satisfiesIE_gImplication_iff_linear_lower_bound`: sharp characterization showing that a
  $g$-generated implication satisfies `(IE)` if and only if it satisfies `(IP)`, equivalently
  $g(1) < \infty$ and $g(1) \cdot x \le g(x)$ for all $x \in [0, 1]$.
- `thm_I_g_andOP`, `thm_I_g_complete_sol_converse`, `thm_I_g_complete_sol_sharp`: characterization
  of the Goguen implication $I_{\mathrm{GG}}$ among $g$-generated implications via `(OP)` and the
  sharp joint characterization via `(IE)` and `(OP)`.
- `sqrtGGenerator`, `isGGenerator_sqrtGGenerator`, `satisfiesIE_gImplication_sqrtGGenerator`,
  `sqrtGGenerator_half_ne_linear`, `gImplication_sqrtGGenerator_ne_goguen`: explicit nonlinear
  counterexample $g(x) = \sqrt{x}$ whose $g$-generated implication satisfies `(IE)` without being
  the Goguen implication.
-/

public section

namespace Papers.arxiv_2012_15752

open scoped ENNReal
open unitInterval

section RescalingAndNormalization

/-- Multiplying a $g$-generator by a positive finite constant $c \in (0, \infty)$ yields a
$g$-generator. -/
theorem IsGGenerator.const_mul {g : I → ℝ≥0∞} (hg : IsGGenerator g) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : IsGGenerator (fun x ↦ c * g x) := by
  refine isGGenerator_iff.mpr ⟨fun _ _ hlt ↦ ?_, ?_, ?_⟩
  · exact ENNReal.mul_lt_mul_right hc0 hctop (hg.strictMono hlt)
  · exact (ENNReal.continuous_const_mul hctop).comp hg.continuous
  · rw [hg.map_zero, mul_zero]

/-- Scaling a $g$-generator by $c \in (0, \infty)$ scales the argument of its pseudoinverse by
$c$: $(c \cdot g)^{(-1)}(c \cdot t) = g^{(-1)}(t)$. -/
theorem gPseudoInv_const_mul {g : I → ℝ≥0∞} (hg : IsGGenerator g) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (t : ℝ≥0∞) :
    gPseudoInv (fun x ↦ c * g x) (IsGGenerator.const_mul hg hc0 hctop) (c * t) =
      gPseudoInv g hg t := by
  by_cases ht : t ≤ g 1
  · set z := gPseudoInv g hg t
    have hgz : (fun x ↦ c * g x) z = c * t := by
      dsimp only
      rw [apply_gPseudoInv hg ht]
    calc
      gPseudoInv (fun x ↦ c * g x) (IsGGenerator.const_mul hg hc0 hctop) (c * t) =
          gPseudoInv (fun x ↦ c * g x) (IsGGenerator.const_mul hg hc0 hctop)
            ((fun x ↦ c * g x) z) := by
        rw [hgz]
      _ = z := gPseudoInv_apply (IsGGenerator.const_mul hg hc0 hctop) z
  · push Not at ht
    have hlt : c * g 1 < c * t := ENNReal.mul_lt_mul_right hc0 hctop ht
    rw [gPseudoInv_of_ge (IsGGenerator.const_mul hg hc0 hctop) hlt.le, gPseudoInv_of_ge hg ht.le]

/-- Rescaling a $g$-generator by any positive finite constant $c \in (0, \infty)$ leaves the
induced $g$-generated fuzzy implication unchanged: $I_{c \cdot g} = I_g$. -/
theorem gImplication_const_mul {g : I → ℝ≥0∞} (hg : IsGGenerator g) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    gImplication (fun x ↦ c * g x) (IsGGenerator.const_mul hg hc0 hctop) =
      gImplication g hg := by
  funext x y
  by_cases hx : x = 0
  · subst hx
    rw [gImplication_zero_left, gImplication_zero_left]
  · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
    rw [gImplication_of_pos (IsGGenerator.const_mul hg hc0 hctop) hxpos,
      gImplication_of_pos hg hxpos]
    have hdiv : c * g y / ENNReal.ofReal (x : ℝ) = c * (g y / ENNReal.ofReal (x : ℝ)) := by
      simp only [div_eq_mul_inv, mul_assoc]
    rw [hdiv, gPseudoInv_const_mul hg hc0 hctop]

/-- Normalized multiplicative generator $g_1(x) = g(x) / g(1)$ on $[0, 1]$. -/
@[expose] noncomputable def normalizedGGenerator (g : I → ℝ≥0∞) (x : I) : ℝ≥0∞ :=
  g x / g 1

/-- Function-level definitional unfolding of `normalizedGGenerator`. -/
lemma normalizedGGenerator_def (g : I → ℝ≥0∞) :
    normalizedGGenerator g = fun x : I ↦ g x / g 1 := rfl

/-- Pointwise evaluation of `normalizedGGenerator`. -/
@[simp, grind =] lemma normalizedGGenerator_apply (g : I → ℝ≥0∞) (x : I) :
    normalizedGGenerator g x = g x / g 1 := rfl

/-- If $g(1) \in (0, \infty)$, then the normalized generator satisfies $g_1(1) = 1$. -/
lemma normalizedGGenerator_one {g : I → ℝ≥0∞} (hg0 : g 1 ≠ 0) (hgtop : g 1 ≠ ⊤) :
    normalizedGGenerator g 1 = 1 := by
  rw [normalizedGGenerator_apply, ENNReal.div_self hg0 hgtop]

/-- If $g$ is a $g$-generator with $g(1) < \infty$, then $g_1(x) = g(x) / g(1)$ is a
$g$-generator. -/
theorem isGGenerator_normalizedGGenerator {g : I → ℝ≥0∞} (hg : IsGGenerator g)
    (hg1 : g 1 < ⊤) : IsGGenerator (normalizedGGenerator g) := by
  have hg1_pos : 0 < g 1 := hg.map_zero ▸ hg.strictMono zero_lt_one
  have hc0 : (g 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ne_of_lt hg1)
  have hctop : (g 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt hg1_pos)
  have heq : normalizedGGenerator g = fun x ↦ (g 1)⁻¹ * g x := by
    funext x
    rw [normalizedGGenerator_apply, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact IsGGenerator.const_mul hg hc0 hctop

/-- When $g(1) < \infty$, the normalized generator $g_1(x) = g(x) / g(1)$ generates the same
fuzzy implication as $g$: $I_{g_1} = I_g$. -/
theorem gImplication_normalizedGGenerator {g : I → ℝ≥0∞} (hg : IsGGenerator g)
    (hg1 : g 1 < ⊤) :
    gImplication (normalizedGGenerator g) (isGGenerator_normalizedGGenerator hg hg1) =
      gImplication g hg := by
  have hg1_pos : 0 < g 1 := hg.map_zero ▸ hg.strictMono zero_lt_one
  have hc0 : (g 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ne_of_lt hg1)
  have hctop : (g 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt hg1_pos)
  have heq : normalizedGGenerator g = fun x ↦ (g 1)⁻¹ * g x := by
    funext x
    rw [normalizedGGenerator_apply, div_eq_mul_inv, mul_comm]
  have hres := gImplication_const_mul hg hc0 hctop
  convert hres using 2

end RescalingAndNormalization

section BasicPropertiesAndExamples

/-- If a $g$-generated fuzzy implication $I_g$ satisfies the iterative functional equation `(IE)`,
then $g(1) < \infty$. -/
theorem lemma_g_imp_FE_1 {g : I → ℝ≥0∞} (hg : IsGGenerator g)
    (hie : SatisfiesIE (gImplication g hg)) : g 1 < ⊤ := by
  by_contra hnot
  have hg1 : g 1 = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
  set h := halfUnitInterval
  have hgh_pos : 0 < g h := hg.map_zero ▸ hg.strictMono zero_lt_halfUnitInterval
  have hgh_lt_top : g h < ⊤ := hg1 ▸ hg.strictMono halfUnitInterval_lt_one
  set d : ℝ≥0∞ := ENNReal.ofReal (h : ℝ)
  have hd_pos : 0 < d := ENNReal.ofReal_pos.mpr (by rw [coe_halfUnitInterval]; norm_num)
  have hd_ne_zero : d ≠ 0 := ne_of_gt hd_pos
  have hd_ne_top : d ≠ ⊤ := ENNReal.ofReal_ne_top
  set t : ℝ≥0∞ := g h / d
  have ht_pos : 0 < t := ENNReal.div_pos_iff.mpr ⟨ne_of_gt hgh_pos, hd_ne_top⟩
  have ht_ne_zero : t ≠ 0 := ne_of_gt ht_pos
  have ht_ne_top : t ≠ ⊤ := ENNReal.div_ne_top (ne_of_lt hgh_lt_top) hd_ne_zero
  set z : I := gImplication g hg h h
  have hz_eval : z = gPseudoInv g hg t := gImplication_of_pos hg zero_lt_halfUnitInterval h
  have hgz : g z = t := by
    rw [hz_eval]
    exact apply_gPseudoInv hg (hg1 ▸ le_top)
  have hz_pos : 0 < z := by
    refine hg.strictMono.lt_iff_lt.mp ?_
    rw [hg.map_zero, hgz]
    exact ht_pos
  have hz_lt_one : z < 1 := by
    refine hg.strictMono.lt_iff_lt.mp ?_
    rw [hgz, hg1]
    exact lt_top_iff_ne_top.mpr ht_ne_top
  have hzz : gImplication g hg z z = z := by
    simpa only [z] using hie h h
  rw [gImplication_of_pos hg hz_pos z] at hzz
  have hgz_div : g z / ENNReal.ofReal (z : ℝ) = g z := by
    have h1 := congrArg g hzz
    rwa [apply_gPseudoInv hg (hg1 ▸ le_top)] at h1
  rw [hgz] at hgz_div
  set dz : ℝ≥0∞ := ENNReal.ofReal (z : ℝ)
  have hdz_pos : 0 < dz := ENNReal.ofReal_pos.mpr (Subtype.coe_lt_coe.mpr hz_pos)
  have hdz_ne_zero : dz ≠ 0 := ne_of_gt hdz_pos
  have hdz_ne_top : dz ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : t * 1 = t * dz := by
    rw [mul_one]
    exact (ENNReal.div_mul_cancel hdz_ne_zero hdz_ne_top).symm.trans (by rw [hgz_div])
  have hdz_one : dz = 1 := ((ENNReal.mul_right_inj ht_ne_zero ht_ne_top).mp hmul).symm
  have hz_one : z = 1 := Subtype.ext <| by
    have h1 := congrArg ENNReal.toReal hdz_one
    simpa only [dz, ENNReal.toReal_ofReal (nonneg z), ENNReal.toReal_one, Set.Icc.coe_one] using h1
  exact (ne_of_lt hz_lt_one) hz_one

/-- If a $g$-generated fuzzy implication $I_g$ satisfies `(IE)`, then the normalized generator
$g_1(x) = g(x) / g(1)$ is well-defined as a $g$-generator and $I_{g_1}$ also satisfies `(IE)`. -/
theorem lemma_g_gen_imp_g_1_FE {g : I → ℝ≥0∞} (hg : IsGGenerator g)
    (hie : SatisfiesIE (gImplication g hg)) :
    ∃ hg1 : IsGGenerator (normalizedGGenerator g),
      SatisfiesIE (gImplication (normalizedGGenerator g) hg1) := by
  have hg1_lt : g 1 < ⊤ := lemma_g_imp_FE_1 hg hie
  refine ⟨isGGenerator_normalizedGGenerator hg hg1_lt, ?_⟩
  rw [gImplication_normalizedGGenerator hg hg1_lt]
  exact hie

/-- Every $g$-generated fuzzy implication satisfying the identity principle `(IP)` satisfies the
functional equation `(IE)`. -/
theorem lemma_g_imp_IP_FE {g : I → ℝ≥0∞} (hg : IsGGenerator g)
    (hip : HasIdentityPrinciple (gImplication g hg)) :
    SatisfiesIE (gImplication g hg) :=
  satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality
    (isFuzzyImplication_gImplication hg) hip (hasLeftNeutrality_gImplication hg)

/-- The Goguen implication $I_{\mathrm{GG}} = I_{g_0}$ generated by $g_0(x) = x$ satisfies both
the identity principle `(IP)` and the functional equation `(IE)`. -/
theorem example_goguen_gImplication_FE :
    HasIdentityPrinciple (gImplication stdGGenerator isGGenerator_stdGGenerator) ∧
      SatisfiesIE (gImplication stdGGenerator isGGenerator_stdGGenerator) := by
  have hip : HasIdentityPrinciple (gImplication stdGGenerator isGGenerator_stdGGenerator) := by
    rw [gImplication_stdGGenerator]
    exact hasIdentityPrinciple_goguenImplication
  exact ⟨hip, lemma_g_imp_IP_FE isGGenerator_stdGGenerator hip⟩

end BasicPropertiesAndExamples

section SharpCharacterization

/-- A $g$-generated implication $I_g$ satisfies the identity principle `(IP)` if and only if
$g(1) < \infty$ and $g(1) \cdot x \le g(x)$ for all $x \in [0, 1]$. -/
theorem hasIdentityPrinciple_gImplication_iff {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    HasIdentityPrinciple (gImplication g hg) ↔
      g 1 < ⊤ ∧ ∀ x : I, g 1 * ENNReal.ofReal (x : ℝ) ≤ g x := by
  refine ⟨fun hip ↦ ⟨lemma_g_imp_FE_1 hg (lemma_g_imp_IP_FE hg hip), fun x ↦ ?_⟩,
    fun ⟨_, hlin⟩ x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx
      simp only [Set.Icc.coe_zero, ENNReal.ofReal_zero, mul_zero, zero_le]
    · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
      have hdx0 : ENNReal.ofReal (x : ℝ) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (Subtype.coe_lt_coe.mpr hxpos))
      have hdxtop : ENNReal.ofReal (x : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hxx : gImplication g hg x x = 1 := hip x
      rw [gImplication_of_pos hg hxpos] at hxx
      have hge : g 1 ≤ g x / ENNReal.ofReal (x : ℝ) := by
        by_contra hnot
        push Not at hnot
        have h1 : g x / ENNReal.ofReal (x : ℝ) = g 1 := by
          have h2 := congrArg g hxx
          rwa [apply_gPseudoInv hg hnot.le] at h2
        exact (ne_of_lt hnot) h1
      exact (ENNReal.le_div_iff_mul_le (Or.inl hdx0) (Or.inl hdxtop)).mp hge
  · by_cases hx : x = 0
    · subst hx
      exact gImplication_zero_left g hg 0
    · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
      have hdx0 : ENNReal.ofReal (x : ℝ) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (Subtype.coe_lt_coe.mpr hxpos))
      have hdxtop : ENNReal.ofReal (x : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [gImplication_of_pos hg hxpos]
      exact gPseudoInv_of_ge hg
        ((ENNReal.le_div_iff_mul_le (Or.inl hdx0) (Or.inl hdxtop)).mpr (hlin x))

/-- Sharp characterization of `(IE)` for $g$-generated implications: $I_g$ satisfies `(IE)` if
and only if $I_g$ satisfies the identity principle `(IP)`. -/
theorem satisfiesIE_gImplication_iff_hasIdentityPrinciple {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    SatisfiesIE (gImplication g hg) ↔ HasIdentityPrinciple (gImplication g hg) := by
  refine ⟨fun hie ↦ ?_, lemma_g_imp_IP_FE hg⟩
  have hg1_top : g 1 < ⊤ := lemma_g_imp_FE_1 hg hie
  by_contra hnot_ip
  rw [hasIdentityPrinciple_iff] at hnot_ip
  push Not at hnot_ip
  rcases hnot_ip with ⟨x₀, hx₀_ne⟩
  have hx₀_ne_zero : x₀ ≠ 0 := fun h ↦ hx₀_ne (h ▸ gImplication_zero_left g hg 0)
  have hx₀_ne_one : x₀ ≠ 1 := fun h ↦ hx₀_ne (h ▸ hasLeftNeutrality_gImplication hg 1)
  have hx₀_pos : 0 < x₀ := unitInterval.pos_iff_ne_zero.mpr hx₀_ne_zero
  have hx₀_lt_one : x₀ < 1 := lt_of_le_of_ne (le_one x₀) hx₀_ne_one
  set z₀ : I := gImplication g hg x₀ x₀
  have hz₀_lt_one : z₀ < 1 := lt_of_le_of_ne (le_one z₀) hx₀_ne
  set dx₀ : ℝ≥0∞ := ENNReal.ofReal (x₀ : ℝ)
  have hdx₀_pos : 0 < dx₀ := ENNReal.ofReal_pos.mpr (Subtype.coe_lt_coe.mpr hx₀_pos)
  have hdx₀top : dx₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  set a : ℝ≥0∞ := g x₀ / dx₀
  have hz₀_eval : z₀ = gPseudoInv g hg a := gImplication_of_pos hg hx₀_pos x₀
  have ha_lt_g1 : a < g 1 := by
    by_contra hnot
    exact (ne_of_lt hz₀_lt_one) (hz₀_eval.trans (gPseudoInv_of_ge hg (le_of_not_gt hnot)))
  have hgz₀ : g z₀ = a := hz₀_eval ▸ apply_gPseudoInv hg ha_lt_g1.le
  have hgx₀_pos : 0 < g x₀ := hg.map_zero ▸ hg.strictMono hx₀_pos
  have ha_pos : 0 < a := ENNReal.div_pos_iff.mpr ⟨ne_of_gt hgx₀_pos, hdx₀top⟩
  have ha_ne_zero : a ≠ 0 := ne_of_gt ha_pos
  have ha_ne_top : a ≠ ⊤ := ne_of_lt (ha_lt_g1.trans hg1_top)
  have hz₀_pos : 0 < z₀ := by
    refine hg.strictMono.lt_iff_lt.mp ?_
    rw [hg.map_zero, hgz₀]
    exact ha_pos
  set dz₀ : ℝ≥0∞ := ENNReal.ofReal (z₀ : ℝ)
  have hdz₀_pos : 0 < dz₀ := ENNReal.ofReal_pos.mpr (Subtype.coe_lt_coe.mpr hz₀_pos)
  have hdz₀0 : dz₀ ≠ 0 := ne_of_gt hdz₀_pos
  have hdz₀top : dz₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hie_z₀ : gImplication g hg z₀ z₀ = z₀ := by
    simpa only [z₀] using hie x₀ x₀
  rw [gImplication_of_pos hg hz₀_pos z₀, hgz₀] at hie_z₀
  have hb_lt_g1 : a / dz₀ < g 1 := by
    by_contra hnot
    exact (ne_of_lt hz₀_lt_one) (hie_z₀.symm.trans (gPseudoInv_of_ge hg (le_of_not_gt hnot)))
  have ha_div : a / dz₀ = a := by
    have h1 := congrArg g hie_z₀
    rwa [apply_gPseudoInv hg hb_lt_g1.le, hgz₀] at h1
  have hmul : a * 1 = a * dz₀ := by
    rw [mul_one]
    exact (ENNReal.div_mul_cancel hdz₀0 hdz₀top).symm.trans (by rw [ha_div])
  have hdz₀_one : dz₀ = 1 := ((ENNReal.mul_right_inj ha_ne_zero ha_ne_top).mp hmul).symm
  have hz₀_one : z₀ = 1 := Subtype.ext <| by
    have h1 := congrArg ENNReal.toReal hdz₀_one
    simpa only [dz₀, ENNReal.toReal_ofReal (nonneg z₀), ENNReal.toReal_one,
      Set.Icc.coe_one] using h1
  exact (ne_of_lt hz₀_lt_one) hz₀_one

/-- A $g$-generated implication $I_g$ satisfies `(IE)` if and only if $g(1) < \infty$ and
$g(1) \cdot x \le g(x)$ for all $x \in [0, 1]$. -/
theorem satisfiesIE_gImplication_iff_linear_lower_bound {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    SatisfiesIE (gImplication g hg) ↔
      g 1 < ⊤ ∧ ∀ x : I, g 1 * ENNReal.ofReal (x : ℝ) ≤ g x :=
  (satisfiesIE_gImplication_iff_hasIdentityPrinciple hg).trans
    (hasIdentityPrinciple_gImplication_iff hg)

end SharpCharacterization

section OrderingPropertyAndGoguenCharacterization

/-- Characterization of the Goguen implication among $g$-generated implications: for any
$g$-generator $g$, the ordering property `(OP)` for $I_g$, linearity $g(x) = c \cdot x$ with
$c \in (0, \infty)$, and $I_g = I_{\mathrm{GG}}$ are equivalent. -/
theorem thm_I_g_andOP {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    [HasOrderingProperty (gImplication g hg),
      g 1 < ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : I, g x = ENNReal.ofReal (c * (x : ℝ)),
      gImplication g hg = goguenImplication].TFAE := by
  tfae_have 1 → 2 := fun hop ↦ by
    obtain ⟨hg1_top, hlower⟩ :=
      (hasIdentityPrinciple_gImplication_iff hg).mp hop.hasIdentityPrinciple
    refine ⟨hg1_top, (g 1).toReal, ?_, fun x ↦ ?_⟩
    · exact ENNReal.toReal_pos (ne_of_gt (hg.map_zero ▸ hg.strictMono zero_lt_one))
        (ne_of_lt hg1_top)
    · have hupper : g x ≤ g 1 * ENNReal.ofReal (x : ℝ) := by
        by_cases hx : x = 0
        · subst hx
          simp only [hg.map_zero, Set.Icc.coe_zero, ENNReal.ofReal_zero, mul_zero, le_rfl]
        · have hxpos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx
          have hdx0 : ENNReal.ofReal (x : ℝ) ≠ 0 :=
            ne_of_gt (ENNReal.ofReal_pos.mpr (Subtype.coe_lt_coe.mpr hxpos))
          have hdxtop : ENNReal.ofReal (x : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
          by_contra hnot
          push Not at hnot
          have hmem : g 1 * ENNReal.ofReal (x : ℝ) ∈ Set.Icc (g 0) (g x) :=
            ⟨hg.map_zero.trans_le zero_le, hnot.le⟩
          rcases intermediate_value_Icc nonneg' hg.continuous.continuousOn hmem with
            ⟨y, _, hgy⟩
          have hy_lt_x : y < x := hg.strictMono.lt_iff_lt.mp (hgy.trans_lt hnot)
          have hdiv : g y / ENNReal.ofReal (x : ℝ) = g 1 := by
            rw [hgy]
            exact ENNReal.mul_div_cancel_right hdx0 hdxtop
          have hxy1 : gImplication g hg x y = 1 := by
            rw [gImplication_of_pos hg hxpos, hdiv, gPseudoInv_apply]
          exact (not_le_of_gt hy_lt_x) ((hop x y).mp hxy1)
      have hgx_eq : g x = g 1 * ENNReal.ofReal (x : ℝ) := le_antisymm hupper (hlower x)
      have hc_nonneg : 0 ≤ (g 1).toReal := ENNReal.toReal_nonneg
      conv_lhs => rw [hgx_eq, ← ENNReal.ofReal_toReal (ne_of_lt hg1_top)]
      rw [← ENNReal.ofReal_mul hc_nonneg]
  tfae_have 2 → 3 := fun ⟨_, c, hc, hgx⟩ ↦ by
    have hc0 : ENNReal.ofReal c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc)
    have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    have heq : g = fun x ↦ ENNReal.ofReal c * stdGGenerator x := by
      funext x
      rw [hgx x, stdGGenerator_apply, ENNReal.ofReal_mul (le_of_lt hc)]
    have hres : gImplication (fun x ↦ ENNReal.ofReal c * stdGGenerator x)
        (IsGGenerator.const_mul isGGenerator_stdGGenerator hc0 hctop) = goguenImplication :=
      (gImplication_const_mul isGGenerator_stdGGenerator hc0 hctop).trans
        gImplication_stdGGenerator
    convert hres using 2
  tfae_have 3 → 1 := fun h ↦ h ▸ hasOrderingProperty_goguenImplication
  tfae_finish

/-- If a $g$-generated implication equals the Goguen implication $I_{\mathrm{GG}}$, then it
satisfies `(IE)`. -/
theorem thm_I_g_complete_sol_converse {g : I → ℝ≥0∞} (hg : IsGGenerator g)
    (h : gImplication g hg = goguenImplication) : SatisfiesIE (gImplication g hg) := by
  rw [h]
  have hip : HasIdentityPrinciple (gImplication stdGGenerator isGGenerator_stdGGenerator) := by
    rw [gImplication_stdGGenerator]
    exact hasIdentityPrinciple_goguenImplication
  have hie := lemma_g_imp_IP_FE isGGenerator_stdGGenerator hip
  rwa [gImplication_stdGGenerator] at hie

/-- Sharp characterization of the Goguen implication among $g$-generated implications:
$I_g = I_{\mathrm{GG}}$ if and only if $I_g$ satisfies both `(IE)` and `(OP)`. -/
theorem thm_I_g_complete_sol_sharp {g : I → ℝ≥0∞} (hg : IsGGenerator g) :
    gImplication g hg = goguenImplication ↔
      SatisfiesIE (gImplication g hg) ∧ HasOrderingProperty (gImplication g hg) := by
  refine ⟨fun h ↦ ⟨thm_I_g_complete_sol_converse hg h,
    h ▸ hasOrderingProperty_goguenImplication⟩, fun ⟨_, hop⟩ ↦ ?_⟩
  have h13 : HasOrderingProperty (gImplication g hg) ↔ gImplication g hg = goguenImplication :=
    (thm_I_g_andOP hg).out 1 3
  exact h13.mp hop

end OrderingPropertyAndGoguenCharacterization

section NonlinearCounterexample

/-- The nonlinear square-root generator $g_{\mathrm{sqrt}}(x) = \sqrt{x}$ on $[0, 1]$. -/
@[expose] noncomputable def sqrtGGenerator (x : I) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (x : ℝ))

/-- Function-level definitional unfolding of `sqrtGGenerator`. -/
lemma sqrtGGenerator_def :
    sqrtGGenerator = fun x : I ↦ ENNReal.ofReal (Real.sqrt (x : ℝ)) := rfl

/-- Pointwise evaluation of `sqrtGGenerator`. -/
@[simp, grind =] lemma sqrtGGenerator_apply (x : I) :
    sqrtGGenerator x = ENNReal.ofReal (Real.sqrt (x : ℝ)) := rfl

/-- The square-root map $g_{\mathrm{sqrt}}(x) = \sqrt{x}$ is a $g$-generator on $[0, 1]$. -/
theorem isGGenerator_sqrtGGenerator : IsGGenerator sqrtGGenerator :=
  IsGGenerator.ofReal (fun _ _ h ↦ Real.sqrt_lt_sqrt (nonneg _) (Subtype.coe_lt_coe.mpr h))
    (Real.continuous_sqrt.comp continuous_subtype_val) (by simp)

/-- The $g$-generated implication $I_{g_{\mathrm{sqrt}}}$ satisfies the identity principle
`(IP)`. -/
theorem hasIdentityPrinciple_gImplication_sqrtGGenerator :
    HasIdentityPrinciple (gImplication sqrtGGenerator isGGenerator_sqrtGGenerator) := by
  refine (hasIdentityPrinciple_gImplication_iff isGGenerator_sqrtGGenerator).mpr ⟨?_, fun x ↦ ?_⟩
  · simp only [sqrtGGenerator_apply, Set.Icc.coe_one, Real.sqrt_one, ENNReal.ofReal_one,
      ENNReal.one_lt_top]
  · simp only [sqrtGGenerator_apply, Set.Icc.coe_one, Real.sqrt_one, ENNReal.ofReal_one, one_mul]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    nlinarith [nonneg x, le_one x]

/-- The $g$-generated implication $I_{g_{\mathrm{sqrt}}}$ satisfies the functional equation
`(IE)`. -/
theorem satisfiesIE_gImplication_sqrtGGenerator :
    SatisfiesIE (gImplication sqrtGGenerator isGGenerator_sqrtGGenerator) :=
  lemma_g_imp_IP_FE isGGenerator_sqrtGGenerator
    hasIdentityPrinciple_gImplication_sqrtGGenerator

/-- The square-root generator $g_{\mathrm{sqrt}}(x) = \sqrt{x}$ is not linear:
$g_{\mathrm{sqrt}}(1/2) \neq g_{\mathrm{sqrt}}(1) \cdot (1/2)$. -/
theorem sqrtGGenerator_half_ne_linear :
    sqrtGGenerator halfUnitInterval ≠
      sqrtGGenerator 1 * ENNReal.ofReal (halfUnitInterval : ℝ) := by
  intro heq
  simp only [sqrtGGenerator_apply, Set.Icc.coe_one, Real.sqrt_one, ENNReal.ofReal_one, one_mul,
    coe_halfUnitInterval] at heq
  have hreal : Real.sqrt (1 / 2) = 1 / 2 := by
    have h1 := congrArg ENNReal.toReal heq
    simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h1
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hreal
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The point $1/8 \in [0, 1]$ used as a concrete witness separating $I_{g_{\mathrm{sqrt}}}$
from the Goguen implication $I_{\mathrm{GG}}$. -/
@[expose] noncomputable def eighthUnitInterval : I := ⟨1 / 8, by norm_num, by norm_num⟩

/-- Coercion of `eighthUnitInterval` to $\mathbb{R}$ equals $1/8$. -/
@[simp, grind =] lemma coe_eighthUnitInterval : (eighthUnitInterval : ℝ) = 1 / 8 := rfl

/-- The $g$-generated implication $I_{g_{\mathrm{sqrt}}}$ is distinct from the Goguen implication
$I_{\mathrm{GG}}$ (they disagree at $(1/2, 1/8)$). -/
theorem gImplication_sqrtGGenerator_ne_goguen :
    gImplication sqrtGGenerator isGGenerator_sqrtGGenerator ≠ goguenImplication := by
  intro heq
  have hval := congrFun (congrFun heq halfUnitInterval) eighthUnitInterval
  rw [gImplication_of_pos isGGenerator_sqrtGGenerator zero_lt_halfUnitInterval] at hval
  have hratio :
      sqrtGGenerator eighthUnitInterval / ENNReal.ofReal (halfUnitInterval : ℝ) =
        sqrtGGenerator halfUnitInterval := by
    simp only [sqrtGGenerator_apply, coe_eighthUnitInterval, coe_halfUnitInterval]
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos hpos]
    congr 1
    have h1 : 0 ≤ Real.sqrt (1 / 8) / (1 / 2) := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    have h2 : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt (1 / 8) / (1 / 2)) ^ 2 = (Real.sqrt (1 / 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  rw [hratio, gPseudoInv_apply] at hval
  have hcoe : (halfUnitInterval : ℝ) =
      (goguenImplication halfUnitInterval eighthUnitInterval : ℝ) :=
    congrArg Subtype.val hval
  rw [coe_goguenImplication_of_pos zero_lt_halfUnitInterval, coe_halfUnitInterval,
    coe_eighthUnitInterval] at hcoe
  norm_num at hcoe

/-- Standing-hypothesis non-vacuity witness for Section 2.5: there exists a $g$-generator $g$
whose induced implication $I_g$ satisfies `(IE)` while $I_g \neq I_{\mathrm{GG}}$ and $g$ is
nonlinear. -/
theorem exists_gGenerator_satisfiesIE_ne_goguen :
    ∃ (g : I → ℝ≥0∞) (hg : IsGGenerator g),
      SatisfiesIE (gImplication g hg) ∧
        gImplication g hg ≠ goguenImplication ∧
        ∃ x : I, g x ≠ g 1 * ENNReal.ofReal (x : ℝ) :=
  ⟨sqrtGGenerator, isGGenerator_sqrtGGenerator,
    satisfiesIE_gImplication_sqrtGGenerator,
    gImplication_sqrtGGenerator_ne_goguen,
    halfUnitInterval, sqrtGGenerator_half_ne_linear⟩

/-- Disproof of **Theorem 2.16** (`\label{thm_FE_gen}`, `NRV_IE.tex`, lines 394–397): it is
false that every $g$-generated fuzzy implication $I_g$ satisfying `(IE)` must have a linear
generator $g(x) = g(1) \cdot x$. -/
theorem not_thm_FE_gen :
    ¬ ∀ (g : I → ℝ≥0∞) (hg : IsGGenerator g),
      SatisfiesIE (gImplication g hg) →
        ∀ x : I, g x = g 1 * ENNReal.ofReal (x : ℝ) := by
  intro h
  exact sqrtGGenerator_half_ne_linear
    (h sqrtGGenerator isGGenerator_sqrtGGenerator
      satisfiesIE_gImplication_sqrtGGenerator halfUnitInterval)

/-- Disproof of **Lemma 2.17** (`\label{lemma_g_imp_FE}`, `NRV_IE.tex`, lines 416–419): while
$g(1) < \infty$ holds (`lemma_g_imp_FE_1`), the full conjunction $g(1) < \infty \wedge \forall x,
g(x) = g(1) \cdot x$ fails for $g_{\mathrm{sqrt}}(x) = \sqrt{x}$. -/
theorem not_lemma_g_imp_FE :
    ¬ ∀ (g : I → ℝ≥0∞) (hg : IsGGenerator g),
      SatisfiesIE (gImplication g hg) →
        g 1 < ⊤ ∧ ∀ x : I, g x = g 1 * ENNReal.ofReal (x : ℝ) := by
  intro h
  exact sqrtGGenerator_half_ne_linear
    ((h sqrtGGenerator isGGenerator_sqrtGGenerator
      satisfiesIE_gImplication_sqrtGGenerator).2 halfUnitInterval)

/-- Disproof of **Theorem 2.19** (`\label{thm:I_g:complete_sol}`, `NRV_IE.tex`, lines 441–451):
the equivalence $I_g \text{ satisfies (IE)} \iff I_g = I_{\mathrm{GG}}$ fails in the forward
direction (`sqrtGGenerator` satisfies `(IE)` without equaling $I_{\mathrm{GG}}$). -/
theorem not_thm_I_g_complete_sol :
    ¬ ∀ (g : I → ℝ≥0∞) (hg : IsGGenerator g),
      (SatisfiesIE (gImplication g hg) ↔ gImplication g hg = goguenImplication) := by
  intro h
  exact gImplication_sqrtGGenerator_ne_goguen
    ((h sqrtGGenerator isGGenerator_sqrtGGenerator).mp
      satisfiesIE_gImplication_sqrtGGenerator)

end NonlinearCounterexample

end Papers.arxiv_2012_15752
