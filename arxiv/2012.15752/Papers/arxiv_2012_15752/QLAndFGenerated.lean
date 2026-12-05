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

/-!
# QL-Implications and $f$-Generated Implications under the Equation `(IE)`

This module formalizes Sections 2.3–2.4 of Nageswara Rao Vemuri, *Some solutions of functional
equation $I(I(y,x), I(x,y))=I(x,y)$ involving fuzzy implications* (`arXiv:2012.15752v1`).

## Main declarations

- `qlOperation`, `IsQLImplication`, `qlImplication`, `hasLeftNeutrality_qlOperation`:
  QL-operations $I_{T, S, N}(x, y) = S(N(x), T(x, y))$, QL-implications, and their left
  neutrality property `(NP)`.
- `lemma_QL_IP`: every QL-implication satisfying the identity principle `(IP)` satisfies `(IE)`.
- `IsPositiveTNorm`, `IsPositiveSNorm`, `IsNonVanishingFuzzyNegation`, `greatestFuzzyNegation`:
  positivity conditions for triangular norms and conorms, non-vanishing fuzzy negations, and
  the greatest fuzzy negation $N_{D_2}$.
- `qlOperation_eq_weber_of_isPositiveSNorm`, `satisfiesIE_qlOperation_of_isPositiveSNorm`,
  `hasIdentityPrinciple_qlOperation_godel`, `satisfiesIE_qlOperation_godel`,
  `qlOperation_drastic_eq_piecewise`, `satisfiesIE_qlOperation_drastic`, `ql_imp_FE`:
  the three families of QL-implications satisfying `(IE)` (positive t-conorm $S$, minimum
  t-norm $T = T_{\mathbf{M}}$, and drastic t-conorm $S = S_D$ with non-vanishing $N$ and
  positive $T$).
- `thm_no_fImplication_satisfiesIE`: no $f$-generated fuzzy implication satisfies `(IE)`.
-/

public section

namespace Papers.arxiv_2012_15752

open unitInterval
open scoped ENNReal

section QLImplications

/-- The QL-operation $I_{T, S, N}(x, y) = S(N(x), T(x, y))$ generated from a triangular norm $T$,
a triangular conorm $S$, and a fuzzy negation $N$. -/
@[expose] def qlOperation (T : TNorm) (S : SNorm) (N : I → I) (x y : I) : I :=
  S (N x) (T x y)

/-- Function-level definitional unfolding of `qlOperation`. -/
lemma qlOperation_def (T : TNorm) (S : SNorm) (N : I → I) :
    qlOperation T S N = fun x y ↦ S (N x) (T x y) := rfl

/-- Pointwise evaluation formula for `qlOperation`. -/
@[simp] lemma qlOperation_apply (T : TNorm) (S : SNorm) (N : I → I) (x y : I) :
    qlOperation T S N x y = S (N x) (T x y) := rfl

/-- A triple $(T, S, N)$ generates a QL-implication when $N$ is a fuzzy negation and the
corresponding QL-operation $I_{T, S, N}$ is a fuzzy implication. -/
@[expose] def IsQLImplication (T : TNorm) (S : SNorm) (N : I → I) : Prop :=
  IsFuzzyNegation N ∧ IsFuzzyImplication (qlOperation T S N)

/-- Definitional unfolding of `IsQLImplication`. -/
lemma isQLImplication_def (T : TNorm) (S : SNorm) (N : I → I) :
    IsQLImplication T S N ↔ IsFuzzyNegation N ∧ IsFuzzyImplication (qlOperation T S N) :=
  Iff.rfl

/-- Pointwise characterization of `IsQLImplication`. -/
@[simp] lemma isQLImplication_iff (T : TNorm) (S : SNorm) (N : I → I) :
    IsQLImplication T S N ↔ IsFuzzyNegation N ∧ IsFuzzyImplication (qlOperation T S N) :=
  Iff.rfl

/-- Bundled QL-implication $I_{T, S, N}$ on `FuzzyImplication`. -/
@[expose] def qlImplication (T : TNorm) (S : SNorm) {N : I → I}
    (hql : IsQLImplication T S N) : FuzzyImplication :=
  FuzzyImplication.ofIsFuzzyImplication (qlOperation T S N) hql.2

/-- Pointwise evaluation of `qlImplication`. -/
@[simp] lemma qlImplication_apply (T : TNorm) (S : SNorm) {N : I → I}
    (hql : IsQLImplication T S N) (x y : I) :
    qlImplication T S hql x y = S (N x) (T x y) := rfl

/-- Every QL-operation built from a fuzzy negation satisfies the left neutrality property
`(NP)`. -/
theorem hasLeftNeutrality_qlOperation (T : TNorm) (S : SNorm) {N : I → I}
    (hN : IsFuzzyNegation N) : HasLeftNeutrality (qlOperation T S N) := fun y ↦ by
  simp only [qlOperation_apply, hN.map_one, T.one_left, S.zero_left]

/-- Every QL-implication satisfying the identity principle `(IP)` satisfies the functional
equation `(IE)`. -/
theorem lemma_QL_IP {T : TNorm} {S : SNorm} {N : I → I}
    (hql : IsQLImplication T S N) (hip : HasIdentityPrinciple (qlOperation T S N)) :
    SatisfiesIE (qlOperation T S N) :=
  satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality
    hql.2 hip (hasLeftNeutrality_qlOperation T S hql.1)

/-- A triangular norm $T$ is positive if $T(x, y) = 0$ holds only when $x = 0$ or $y = 0$. -/
@[expose] def IsPositiveTNorm (T : TNorm) : Prop :=
  ∀ x y : I, T x y = 0 ↔ x = 0 ∨ y = 0

/-- Definitional unfolding of `IsPositiveTNorm`. -/
lemma isPositiveTNorm_def (T : TNorm) :
    IsPositiveTNorm T ↔ ∀ x y : I, T x y = 0 ↔ x = 0 ∨ y = 0 := Iff.rfl

/-- Pointwise characterization of `IsPositiveTNorm`. -/
@[simp] lemma isPositiveTNorm_iff (T : TNorm) :
    IsPositiveTNorm T ↔ ∀ x y : I, T x y = 0 ↔ x = 0 ∨ y = 0 := Iff.rfl

/-- A triangular conorm $S$ is positive if $S(x, y) = 1$ holds only when $x = 1$ or $y = 1$. -/
@[expose] def IsPositiveSNorm (S : SNorm) : Prop :=
  ∀ x y : I, S x y = 1 ↔ x = 1 ∨ y = 1

/-- Definitional unfolding of `IsPositiveSNorm`. -/
lemma isPositiveSNorm_def (S : SNorm) :
    IsPositiveSNorm S ↔ ∀ x y : I, S x y = 1 ↔ x = 1 ∨ y = 1 := Iff.rfl

/-- Pointwise characterization of `IsPositiveSNorm`. -/
@[simp] lemma isPositiveSNorm_iff (S : SNorm) :
    IsPositiveSNorm S ↔ ∀ x y : I, S x y = 1 ↔ x = 1 ∨ y = 1 := Iff.rfl

/-- A fuzzy negation $N$ is non-vanishing if $N(x) = 0$ holds if and only if $x = 1$. -/
@[expose] def IsNonVanishingFuzzyNegation (N : I → I) : Prop :=
  IsFuzzyNegation N ∧ ∀ x : I, N x = 0 ↔ x = 1

/-- Definitional unfolding of `IsNonVanishingFuzzyNegation`. -/
lemma isNonVanishingFuzzyNegation_def (N : I → I) :
    IsNonVanishingFuzzyNegation N ↔ IsFuzzyNegation N ∧ ∀ x : I, N x = 0 ↔ x = 1 :=
  Iff.rfl

/-- Pointwise characterization of `IsNonVanishingFuzzyNegation`. -/
@[simp] lemma isNonVanishingFuzzyNegation_iff (N : I → I) :
    IsNonVanishingFuzzyNegation N ↔ IsFuzzyNegation N ∧ ∀ x : I, N x = 0 ↔ x = 1 :=
  Iff.rfl

/-- The greatest fuzzy negation $N_{D_2}$ on $[0, 1]$, defined by $N_{D_2}(1) = 0$ and
$N_{D_2}(x) = 1$ for all $x < 1$. -/
@[expose] noncomputable def greatestFuzzyNegation (x : I) : I := by
  classical exact if x = 1 then 0 else 1

/-- Pointwise evaluation formula for `greatestFuzzyNegation`. -/
@[simp] lemma greatestFuzzyNegation_apply (x : I) [Decidable (x = 1)] :
    greatestFuzzyNegation x = if x = 1 then 0 else 1 := by
  dsimp only [greatestFuzzyNegation]; split_ifs <;> rfl

/-- The greatest fuzzy negation $N_{D_2}$ satisfies the axioms of a fuzzy negation. -/
theorem isFuzzyNegation_greatestFuzzyNegation : IsFuzzyNegation greatestFuzzyNegation := by
  classical
  refine isFuzzyNegation_iff.mpr ⟨?_, ?_, fun x₁ x₂ hx ↦ ?_⟩
  · simp [greatestFuzzyNegation_apply]
  · simp [greatestFuzzyNegation_apply]
  · by_cases h₂ : x₂ = 1
    · simp [greatestFuzzyNegation_apply, h₂]
    · have h₁ : x₁ ≠ 1 := fun h1 ↦ h₂ (le_antisymm (le_one x₂) (h1 ▸ hx))
      simp [greatestFuzzyNegation_apply, h₁, h₂]

private lemma le_one_I (x : I) : x ≤ 1 :=
  Subtype.mk_le_mk.mpr (unitInterval.le_one x)

/-- If $I_{T, S, N}$ is a QL-implication and $S$ is a positive triangular conorm, then $N$
must coincide with the greatest fuzzy negation $N_{D_2}$. -/
theorem negation_eq_greatestFuzzyNegation_of_isPositiveSNorm
    {T : TNorm} {S : SNorm} {N : I → I}
    (hql : IsQLImplication T S N) (hS : IsPositiveSNorm S) :
    N = greatestFuzzyNegation := by
  classical
  funext x
  rw [greatestFuzzyNegation_apply]
  by_cases hx1 : x = 1
  · subst hx1
    simp [hql.1.map_one]
  · simp only [hx1, ↓reduceIte]
    by_contra hNx1
    have hS_ne_one : S (N x) x ≠ 1 := by
      intro hEq
      rcases (hS (N x) x).mp hEq with h1 | h2
      · exact hNx1 h1
      · exact hx1 h2
    have hS_lt_one : (S (N x) x : ℝ) < 1 :=
      lt_of_le_of_ne (S (N x) x).2.2 (Subtype.coe_ne_coe.mpr hS_ne_one)
    let y : I := ⟨((S (N x) x : ℝ) + 1) / 2,
      by linarith [(S (N x) x).2.1], by linarith⟩
    have hSy : S (N x) x < y := by
      change (S (N x) x : ℝ) < ((S (N x) x : ℝ) + 1) / 2
      linarith
    have h1y : qlOperation T S N 1 y = y :=
      hasLeftNeutrality_qlOperation T S hql.1 y
    have hy_le : y ≤ qlOperation T S N x y :=
      calc
        y = qlOperation T S N 1 y := h1y.symm
        _ ≤ qlOperation T S N x y := hql.2.anti_left y (le_one_I x)
    have hxy_le : qlOperation T S N x y ≤ S (N x) x :=
      S.mono_right (N x) (T.le_left x y)
    exact not_lt_of_ge (hy_le.trans hxy_le) hSy

/-- If $I_{T, S, N}$ is a QL-implication and $S$ is a positive triangular conorm, then
$I_{T, S, N}$ coincides with the Weber fuzzy implication $I_{\mathbf{WB}}$. -/
theorem qlOperation_eq_weber_of_isPositiveSNorm
    {T : TNorm} {S : SNorm} {N : I → I}
    (hql : IsQLImplication T S N) (hS : IsPositiveSNorm S) :
    qlOperation T S N = weberImplication := by
  classical
  have hN : N = greatestFuzzyNegation :=
    negation_eq_greatestFuzzyNegation_of_isPositiveSNorm hql hS
  funext x y
  rw [hN, qlOperation_apply, greatestFuzzyNegation_apply, weberImplication_apply]
  by_cases hx1 : x = 1
  · subst hx1
    simp [T.one_left, S.zero_left]
  · have hxlt : x < 1 := lt_of_le_of_ne (le_one x) hx1
    simp [hx1, hxlt, S.one_left]

/-- Every QL-implication generated from a positive triangular conorm $S$ satisfies `(IE)`. -/
theorem satisfiesIE_qlOperation_of_isPositiveSNorm
    {T : TNorm} {S : SNorm} {N : I → I}
    (hql : IsQLImplication T S N) (hS : IsPositiveSNorm S) :
    SatisfiesIE (qlOperation T S N) := by
  rw [qlOperation_eq_weber_of_isPositiveSNorm hql hS]
  exact satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality
    isFuzzyImplication_weberImplication
    hasIdentityPrinciple_weberImplication
    hasLeftNeutrality_weberImplication

/-- Every QL-implication generated from the minimum triangular norm $T = T_{\mathbf{M}}$
(`TNorm.godel`) satisfies the identity principle `(IP)`. -/
theorem hasIdentityPrinciple_qlOperation_godel {S : SNorm} {N : I → I}
    (hql : IsQLImplication TNorm.godel S N) :
    HasIdentityPrinciple (qlOperation TNorm.godel S N) := fun x ↦ by
  have h1 : qlOperation TNorm.godel S N x 1 = 1 := hql.2.one_right x
  simp only [qlOperation_apply, TNorm.godel_apply] at h1
  rw [min_eq_left (le_one_I x)] at h1
  simpa only [qlOperation_apply, TNorm.godel_apply, min_self] using h1

/-- Every QL-implication generated from the minimum triangular norm $T = T_{\mathbf{M}}$
(`TNorm.godel`) satisfies the functional equation `(IE)`. -/
theorem satisfiesIE_qlOperation_godel {S : SNorm} {N : I → I}
    (hql : IsQLImplication TNorm.godel S N) :
    SatisfiesIE (qlOperation TNorm.godel S N) :=
  lemma_QL_IP hql (hasIdentityPrinciple_qlOperation_godel hql)

/-- For the drastic triangular conorm $S = S_D$, a non-vanishing fuzzy negation $N$, and a
positive triangular norm $T$, the QL-operation $I_{T, S_D, N}$ agrees with the piecewise
$(S_D, N)$-implication formula. -/
theorem qlOperation_drastic_eq_piecewise {T : TNorm} {N : I → I}
    (hnv : IsNonVanishingFuzzyNegation N) (hT : IsPositiveTNorm T) :
    qlOperation T SNorm.drastic N = drasticSNPiecewise N := by
  classical
  funext x y
  simp only [qlOperation_apply, SNorm.drastic_apply, drasticSNPiecewise_apply, min_eq_zero_iff]
  by_cases hx1 : x = 1
  · subst hx1
    simp [hnv.1.map_one, T.one_left]
  · simp only [hx1, ↓reduceIte]
    have hNx0 : N x ≠ 0 := fun h ↦ hx1 ((hnv.2 x).mp h)
    by_cases hy0 : y = 0
    · subst hy0
      simp [T.zero_right]
    · simp only [hy0, ↓reduceIte]
      by_cases hx0 : x = 0
      · subst hx0
        simp [hnv.1.map_zero, T.zero_left]
      · have hT0 : T x y ≠ 0 := fun h ↦ by
          rcases (hT x y).mp h with h1 | h2
          · exact hx0 h1
          · exact hy0 h2
        simp [hNx0, hT0]

/-- Every QL-operation generated from the drastic triangular conorm $S = S_D$, a non-vanishing
fuzzy negation $N$, and a positive triangular norm $T$ satisfies `(IE)`. -/
theorem satisfiesIE_qlOperation_drastic {T : TNorm} {N : I → I}
    (hnv : IsNonVanishingFuzzyNegation N) (hT : IsPositiveTNorm T) :
    SatisfiesIE (qlOperation T SNorm.drastic N) := by
  rw [qlOperation_drastic_eq_piecewise hnv hT,
    ← anImplication_drastic_eq_piecewise_of_nonVanishing hnv.1 (fun x hx ↦ (hnv.2 x).mp hx)]
  exact satisfiesIE_anImplication_drastic hnv.1

/-- Sufficient conditions under which a QL-implication $I_{T, S, N}$ satisfies the functional
equation `(IE)`: (i) $S$ is a positive triangular conorm, (ii) $T = T_{\mathbf{M}}$ is the
minimum triangular norm, or (iii) $S = S_D$ is the drastic triangular conorm, $N$ is a
non-vanishing fuzzy negation, and $T$ is a positive triangular norm. -/
theorem ql_imp_FE {T : TNorm} {S : SNorm} {N : I → I}
    (hql : IsQLImplication T S N)
    (hcase : IsPositiveSNorm S ∨ T = TNorm.godel ∨
      (S = SNorm.drastic ∧ IsNonVanishingFuzzyNegation N ∧ IsPositiveTNorm T)) :
    SatisfiesIE (qlOperation T S N) := by
  rcases hcase with hS | rfl | ⟨rfl, hnv, hT⟩
  · exact satisfiesIE_qlOperation_of_isPositiveSNorm hql hS
  · exact satisfiesIE_qlOperation_godel hql
  · exact satisfiesIE_qlOperation_drastic hnv hT

/-- Bundled version of `ql_imp_FE` for `qlImplication`. -/
theorem qlImplication_satisfiesIE {T : TNorm} {S : SNorm} {N : I → I}
    (hql : IsQLImplication T S N)
    (hcase : IsPositiveSNorm S ∨ T = TNorm.godel ∨
      (S = SNorm.drastic ∧ IsNonVanishingFuzzyNegation N ∧ IsPositiveTNorm T)) :
    SatisfiesIE (qlImplication T S hql) :=
  ql_imp_FE hql hcase

/-- For the drastic triangular conorm $S = S_D$, any non-vanishing fuzzy negation $N$, and any
positive triangular norm $T$, the triple $(T, S_D, N)$ generates a QL-implication. -/
theorem isQLImplication_drastic_of_nonVanishing_of_isPositiveTNorm {T : TNorm} {N : I → I}
    (hnv : IsNonVanishingFuzzyNegation N) (hT : IsPositiveTNorm T) :
    IsQLImplication T SNorm.drastic N := by
  refine ⟨hnv.1, ?_⟩
  rw [qlOperation_drastic_eq_piecewise hnv hT,
    ← anImplication_drastic_eq_piecewise_of_nonVanishing hnv.1 (fun x hx ↦ (hnv.2 x).mp hx)]
  exact SNorm.drastic.isFuzzyImplication_anImplication hnv.1

/-- Non-vacuity witness for Theorem 2.8(ii): $(T_{\mathbf{M}}, S_{\mathbf{L}}, N_{\mathbf{C}})$
generates a QL-implication (the Łukasiewicz implication). -/
theorem isQLImplication_godel_lukasiewicz :
    IsQLImplication TNorm.godel SNorm.lukasiewicz σ := by
  refine ⟨isFuzzyNegation_iff.mpr ⟨symm_zero, symm_one, fun x y hxy ↦ ?_⟩, ?_⟩
  · change 1 - (y : ℝ) ≤ 1 - (x : ℝ)
    linarith [show (x : ℝ) ≤ (y : ℝ) from hxy]
  · have heq : qlOperation TNorm.godel SNorm.lukasiewicz σ = lukasiewiczImplication := by
      funext x y
      apply Subtype.ext
      simp only [qlOperation_apply, SNorm.coe_lukasiewicz, TNorm.godel_apply,
        coe_lukasiewiczImplication]
      change min 1 ((1 - (x : ℝ)) + min (x : ℝ) (y : ℝ)) = min 1 (1 - (x : ℝ) + (y : ℝ))
      by_cases hxy : (x : ℝ) ≤ (y : ℝ)
      · rw [min_eq_left hxy, min_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right (le_of_not_ge hxy)]
    rw [heq]
    exact isFuzzyImplication_lukasiewiczImplication

end QLImplications

section FGeneratedImplications

/-- No $f$-generated fuzzy implication satisfies the functional equation `(IE)`. -/
theorem thm_no_fImplication_satisfiesIE (f : I → ℝ≥0∞) (hf : IsFGenerator f) :
    ¬ SatisfiesIE (fImplication f hf) := by
  intro hie
  let u : I := halfUnitInterval
  have hu0 : (0 : I) < u := zero_lt_halfUnitInterval
  have hu1 : u < 1 := halfUnitInterval_lt_one
  have hfu_pos : 0 < f u := hf.map_one ▸ hf.strictAnti hu1
  have hfu_ne_zero : f u ≠ 0 := ne_of_gt hfu_pos
  have hfu_lt_f0 : f u < f 0 := hf.strictAnti hu0
  have hfu_ne_top : f u ≠ ⊤ := ne_top_of_lt hfu_lt_f0
  have hu_ofReal_pos : 0 < ENNReal.ofReal (u : ℝ) := ENNReal.ofReal_pos.mpr hu0
  let a : ℝ≥0∞ := ENNReal.ofReal (u : ℝ) * f u
  have ha0 : a ≠ 0 := mul_ne_zero (ne_of_gt hu_ofReal_pos) hfu_ne_zero
  have hatop : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfu_ne_top
  have ha_le : a ≤ f 0 := by
    calc
      ENNReal.ofReal (u : ℝ) * f u ≤ 1 * f 0 :=
        mul_le_mul' (ENNReal.ofReal_le_one.mpr u.2.2) (hf.le_apply_zero u)
      _ = f 0 := one_mul (f 0)
  let z : I := fImplication f hf u u
  have hfz : f z = a := by
    change f (fPseudoInv f hf a) = a
    exact apply_fPseudoInv hf ha_le
  let b : ℝ≥0∞ := ENNReal.ofReal (z : ℝ) * a
  have hb_le : b ≤ f 0 := by
    calc
      ENNReal.ofReal (z : ℝ) * a ≤ 1 * f 0 :=
        mul_le_mul' (ENNReal.ofReal_le_one.mpr z.2.2) ha_le
      _ = f 0 := one_mul (f 0)
  have hzz : fImplication f hf z z = z := hie u u
  have hfz2 : f (fImplication f hf z z) = f z := congrArg f hzz
  have hfb : f (fImplication f hf z z) = b := by
    rw [fImplication_apply, hfz]
    exact apply_fPseudoInv hf hb_le
  have hba : ENNReal.ofReal (z : ℝ) * a = a := hfb.symm.trans (hfz2.trans hfz)
  have hz_ofReal_one : ENNReal.ofReal (z : ℝ) = 1 :=
    (ENNReal.mul_eq_right ha0 hatop).mp hba
  have hz_real_one : (z : ℝ) = 1 := by
    rw [← ENNReal.ofReal_one] at hz_ofReal_one
    exact (ENNReal.ofReal_eq_ofReal_iff z.2.1 zero_le_one).mp hz_ofReal_one
  have hz1 : z = 1 := Subtype.ext hz_real_one
  have ha_zero : a = 0 := by
    rw [← hfz, hz1, hf.map_one]
  exact ha0 ha_zero

end FGeneratedImplications

end Papers.arxiv_2012_15752
