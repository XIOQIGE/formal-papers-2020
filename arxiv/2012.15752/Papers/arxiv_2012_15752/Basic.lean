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

public import PaperLib.Logic.ManyValued.FuzzyImplication
public import PaperLib.Logic.ManyValued.GeneratedImplication

/-!
# Functional Equation (IE), Algebraic Operation $\triangledown$, $R$-, and $(S, N)$-Implications

This module formalizes Section 1 and Sections 2.1–2.2 of Nageswara Rao Vemuri, *Some solutions of
functional equation $I(I(y,x), I(x,y))=I(x,y)$ involving fuzzy implications* (`arXiv:2012.15752v1`).

## Main declarations

- `SatisfiesIE`, `SatisfiesGFE`, `HasLeftNeutralityOnRange`: the iterative functional equation
  `(IE)`, the generalized functional equation `(GFE)`, and left neutrality on the range of $I$.
- `triangledown`, `triangledown_isFuzzyImplication`, `triangledown_assoc`,
  `FuzzyImplication.triangledown`, `FuzzyImplication.triangledown_self_eq_self_iff`: the binary
  operation $(I \triangledown J)(x, y) = I(J(y, x), J(x, y))$ on fuzzy implications, its semigroup
  associativity, and its idempotent characterization of `(IE)`.
- `thm_OP_FE`, `satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality`: Theorem 2.1 (equivalence
  of `(IE)` and `(NP)` on the range under `(OP)`) and its corollary under `(IP)` and `(NP)`.
- `rImplication`, `thm_FE_R_imp`: Theorem 2.3 showing every $R$-implication satisfies `(IE)`.
- `snImplication`, `thm_SN_imp_cases_FE`, `not_anImplication_drastic_eq_piecewise_godel`:
  Theorem 2.5 establishing `(IE)` for $(S, N)$-implications with $S = \max$, $S = S_D$, or
  $S(N(x), x) = 1$, together with a counterexample showing that the intermediate piecewise formula
  in the proof of case (ii) requires non-vanishing $N$.
-/

public section

namespace Papers.arxiv_2012_15752

open unitInterval

section FunctionalEquationsAndTriangledown

variable {J J₁ J₂ J₃ J₄ : I → I → I}

/-- A binary operation $I : [0, 1]^2 \to [0, 1]$ satisfies the iterative functional equation `(IE)`
if $I(I(y, x), I(x, y)) = I(x, y)$ for all $x, y \in [0, 1]$. -/
@[expose] def SatisfiesIE (J : I → I → I) : Prop :=
  ∀ x y : I, J (J y x) (J x y) = J x y

/-- Definitional unfolding of `SatisfiesIE`. -/
lemma satisfiesIE_def (J : I → I → I) :
    SatisfiesIE J ↔ ∀ x y : I, J (J y x) (J x y) = J x y := Iff.rfl

/-- Pointwise simplification lemma for `SatisfiesIE`. -/
@[simp] lemma satisfiesIE_iff :
    SatisfiesIE J ↔ ∀ x y : I, J (J y x) (J x y) = J x y := Iff.rfl

/-- Four binary operations $(I_1, I_2, I_3, I_4)$ on $[0, 1]$ satisfy the generalized functional
equation `(GFE)` if $I_1(I_2(y, x), I_3(x, y)) = I_4(x, y)$ for all $x, y \in [0, 1]$. -/
@[expose] def SatisfiesGFE (J₁ J₂ J₃ J₄ : I → I → I) : Prop :=
  ∀ x y : I, J₁ (J₂ y x) (J₃ x y) = J₄ x y

/-- Definitional unfolding of `SatisfiesGFE`. -/
lemma satisfiesGFE_def (J₁ J₂ J₃ J₄ : I → I → I) :
    SatisfiesGFE J₁ J₂ J₃ J₄ ↔ ∀ x y : I, J₁ (J₂ y x) (J₃ x y) = J₄ x y := Iff.rfl

/-- Pointwise simplification lemma for `SatisfiesGFE`. -/
@[simp] lemma satisfiesGFE_iff :
    SatisfiesGFE J₁ J₂ J₃ J₄ ↔ ∀ x y : I, J₁ (J₂ y x) (J₃ x y) = J₄ x y := Iff.rfl

/-- Specializing `(GFE)` to $I_1 = I_2 = I_3 = I_4 = I$ recovers `(IE)`. -/
theorem satisfiesGFE_self_iff_satisfiesIE : SatisfiesGFE J J J J ↔ SatisfiesIE J := Iff.rfl

/-- A binary operation $I : [0, 1]^2 \to [0, 1]$ satisfies the left neutrality property `(NP)` on
its range if $I(1, I(x, y)) = I(x, y)$ for all $x, y \in [0, 1]$. -/
@[expose] def HasLeftNeutralityOnRange (J : I → I → I) : Prop :=
  ∀ x y : I, J 1 (J x y) = J x y

/-- Definitional unfolding of `HasLeftNeutralityOnRange`. -/
lemma hasLeftNeutralityOnRange_def (J : I → I → I) :
    HasLeftNeutralityOnRange J ↔ ∀ x y : I, J 1 (J x y) = J x y := Iff.rfl

/-- Pointwise simplification lemma for `HasLeftNeutralityOnRange`. -/
@[simp] lemma hasLeftNeutralityOnRange_iff :
    HasLeftNeutralityOnRange J ↔ ∀ x y : I, J 1 (J x y) = J x y := Iff.rfl

/-- `HasLeftNeutralityOnRange J` is equivalent to $J(1, \alpha) = \alpha$ for every $\alpha$ in
the set-theoretic range of $J$. -/
theorem hasLeftNeutralityOnRange_iff_mem_range :
    HasLeftNeutralityOnRange J ↔ ∀ α ∈ Set.range (Function.uncurry J), J 1 α = α := by
  refine ⟨fun h α hα ↦ ?_, fun h x y ↦ h (J x y) ⟨(x, y), rfl⟩⟩
  rcases hα with ⟨⟨x, y⟩, rfl⟩
  exact h x y

/-- Every binary operation satisfying global left neutrality `(NP)` satisfies `(NP)` on its
range. -/
theorem HasLeftNeutrality.hasLeftNeutralityOnRange (h : HasLeftNeutrality J) :
    HasLeftNeutralityOnRange J := fun x y ↦ h (J x y)

/-- Vemuri–Jayaram composition $(I \triangledown J)(x, y) = I(J(y, x), J(x, y))$ on $[0, 1]^2$. -/
@[expose] def triangledown (J₁ J₂ : I → I → I) (x y : I) : I :=
  J₁ (J₂ y x) (J₂ x y)

/-- Function-level definitional unfolding of `triangledown`. -/
lemma triangledown_def (J₁ J₂ : I → I → I) :
    triangledown J₁ J₂ = fun x y ↦ J₁ (J₂ y x) (J₂ x y) := rfl

/-- Pointwise evaluation formula for `triangledown`. -/
@[simp] lemma triangledown_apply (J₁ J₂ : I → I → I) (x y : I) :
    triangledown J₁ J₂ x y = J₁ (J₂ y x) (J₂ x y) := rfl

/-- Scoped infix notation `I ▽ J` for `triangledown I J`. -/
scoped infixl:65 " ▽ " => triangledown

/-- If $I_1$ and $I_2$ are fuzzy implications, then $I_1 \triangledown I_2$ is a fuzzy
implication. -/
theorem triangledown_isFuzzyImplication (h₁ : IsFuzzyImplication J₁)
    (h₂ : IsFuzzyImplication J₂) : IsFuzzyImplication (J₁ ▽ J₂) := by
  refine isFuzzyImplication_iff.mpr ⟨fun x₁ x₂ y hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_, ?_, ?_, ?_⟩
  · exact (h₁.anti_left _ (h₂.mono_right y hx)).trans (h₁.mono_right _ (h₂.anti_left y hx))
  · exact (h₁.anti_left _ (h₂.anti_left x hy)).trans (h₁.mono_right _ (h₂.mono_right x hy))
  · simp only [triangledown_apply, h₂.zero_zero, h₁.one_one]
  · simp only [triangledown_apply, h₂.one_one, h₁.one_one]
  · simp only [triangledown_apply, h₂.zero_left, h₂.one_zero, h₁.one_zero]

/-- The binary operation $\triangledown$ is associative on $[0, 1]^2 \to [0, 1]$. -/
theorem triangledown_assoc (J₁ J₂ J₃ : I → I → I) :
    (J₁ ▽ J₂) ▽ J₃ = J₁ ▽ (J₂ ▽ J₃) := by
  funext x y; rfl

/-- A binary operation $I$ is idempotent under $\triangledown$ iff it satisfies `(IE)`. -/
theorem triangledown_self_eq_self_iff : J ▽ J = J ↔ SatisfiesIE J := by
  refine ⟨fun h x y ↦ congrFun (congrFun h x) y, fun h ↦ funext fun x ↦ funext fun y ↦ h x y⟩

/-- Bundled Vemuri–Jayaram composition $I \triangledown J$ on `FuzzyImplication`. -/
@[expose] def FuzzyImplication.triangledown (J₁ J₂ : FuzzyImplication) : FuzzyImplication :=
  FuzzyImplication.ofIsFuzzyImplication (J₁ ▽ J₂)
    (triangledown_isFuzzyImplication J₁.isFuzzyImplication J₂.isFuzzyImplication)

/-- Pointwise evaluation of `FuzzyImplication.triangledown`. -/
@[simp] lemma FuzzyImplication.triangledown_apply (J₁ J₂ : FuzzyImplication) (x y : I) :
    FuzzyImplication.triangledown J₁ J₂ x y = J₁ (J₂ y x) (J₂ x y) := rfl

/-- Semigroup associativity of `FuzzyImplication.triangledown`. -/
theorem FuzzyImplication.triangledown_assoc (J₁ J₂ J₃ : FuzzyImplication) :
    FuzzyImplication.triangledown (FuzzyImplication.triangledown J₁ J₂) J₃ =
      FuzzyImplication.triangledown J₁ (FuzzyImplication.triangledown J₂ J₃) := by
  ext x y; rfl

/-- Idempotents of `(FuzzyImplication, ▽)` are precisely the solutions of `(IE)`. -/
theorem FuzzyImplication.triangledown_self_eq_self_iff (J : FuzzyImplication) :
    FuzzyImplication.triangledown J J = J ↔ SatisfiesIE J :=
  ⟨fun h x y ↦
    congrFun (DFunLike.congr_fun (show FuzzyImplication.triangledown J J = J from h) x) y,
    fun h ↦ FuzzyImplication.ext fun x y ↦ h x y⟩

end FunctionalEquationsAndTriangledown

section GeneralCriteriaAndRImplications

open unitInterval

variable {J : I → I → I}

/-- **Theorem 2.1** (`thm:OP_FE`): If $I$ satisfies the ordering property `(OP)`, then $I$
satisfies `(IE)` if and only if $I$ satisfies `(NP)` on its range. -/
theorem thm_OP_FE (hop : HasOrderingProperty J) :
    SatisfiesIE J ↔ HasLeftNeutralityOnRange J := by
  refine ⟨fun hie x₀ y₀ ↦ ?_, fun hnp x y ↦ ?_⟩
  · by_cases h1 : J x₀ y₀ = 1
    · rw [h1]; exact (hop 1 1).mpr le_rfl
    · have hnotle : ¬ (x₀ ≤ y₀) := fun hle ↦ h1 ((hop x₀ y₀).mpr hle)
      have hyx : J y₀ x₀ = 1 := (hop y₀ x₀).mpr (le_of_not_ge hnotle)
      calc
        J 1 (J x₀ y₀) = J (J y₀ x₀) (J x₀ y₀) := by rw [hyx]
        _ = J x₀ y₀ := hie x₀ y₀
  · rcases le_total x y with hxy | hyx
    · have h1 : J x y = 1 := (hop x y).mpr hxy
      rw [h1]
      exact (hop (J y x) 1).mpr (le_one _)
    · have h1 : J y x = 1 := (hop y x).mpr hyx
      rw [h1, hnp x y]

/-- Bundled version of Theorem 2.1 for `FuzzyImplication`. -/
theorem FuzzyImplication.satisfiesIE_iff_hasLeftNeutralityOnRange (J : FuzzyImplication)
    (hop : HasOrderingProperty J) : SatisfiesIE J ↔ HasLeftNeutralityOnRange J :=
  thm_OP_FE hop

/-- Any fuzzy implication satisfying both the identity principle `(IP)` and left neutrality
`(NP)` satisfies `(IE)`. -/
theorem satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality
    (hJ : IsFuzzyImplication J) (hip : HasIdentityPrinciple J) (hnp : HasLeftNeutrality J) :
    SatisfiesIE J := fun x y ↦ by
  rcases le_total x y with hxy | hyx
  · have h1 : J x y = 1 := le_antisymm (le_one _) ((hip x).symm.trans_le (hJ.mono_right x hxy))
    rw [h1, hJ.one_right]
  · have h1 : J y x = 1 := le_antisymm (le_one _) ((hip y).symm.trans_le (hJ.mono_right y hyx))
    rw [h1, hnp]

/-- Bundled $R$-implication $I_T(x, y) = \sup\{t \in [0, 1] \mid T(x, t) \le y\}$ generated from a
triangular norm $T$. -/
@[expose] noncomputable def rImplication (T : TNorm) : FuzzyImplication :=
  FuzzyImplication.ofIsFuzzyImplication T.resid T.isFuzzyImplication_resid

/-- Pointwise evaluation of `rImplication T`. -/
@[simp] lemma rImplication_apply (T : TNorm) (x y : I) :
    rImplication T x y = T.resid x y := rfl

/-- **Theorem 2.3** (`thm_FE_R_imp`): Every $R$-implication $I_T$ generated from a triangular norm
$T$ satisfies the functional equation `(IE)`. -/
theorem thm_FE_R_imp (T : TNorm) : SatisfiesIE T.resid :=
  satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality
    T.isFuzzyImplication_resid T.hasIdentityPrinciple_resid T.hasLeftNeutrality_resid

/-- Bundled version of Theorem 2.3 for `rImplication T`. -/
theorem thm_FE_rImplication (T : TNorm) : SatisfiesIE (rImplication T) :=
  thm_FE_R_imp T

end GeneralCriteriaAndRImplications

section SNImplications

open unitInterval

/-- Bundled $(S, N)$-implication $I_{S, N}(x, y) = S(N(x), y)$ generated from a triangular conorm
$S$ and a fuzzy negation $N$. -/
@[expose] def snImplication (S : SNorm) {N : I → I} (hN : IsFuzzyNegation N) : FuzzyImplication :=
  FuzzyImplication.ofIsFuzzyImplication (anImplication S N)
    (S.isFuzzyImplication_anImplication hN)

/-- Pointwise evaluation of `snImplication S hN`. -/
@[simp] lemma snImplication_apply (S : SNorm) {N : I → I} (hN : IsFuzzyNegation N) (x y : I) :
    snImplication S hN x y = S (N x) y := rfl

/-- **Theorem 2.5(i)**: For the maximum t-conorm $S = \max$ (`SNorm.godel`) and any fuzzy negation
$N$, the $(S, N)$-implication $I_{\max, N}(x, y) = \max(N(x), y)$ satisfies `(IE)`. -/
theorem satisfiesIE_anImplication_godel {N : I → I} (hN : IsFuzzyNegation N) :
    SatisfiesIE (anImplication SNorm.godel N) := fun x y ↦ by
  simp only [anImplication_apply, SNorm.godel_apply]
  rcases le_total x (N y) with hxy | hyx
  · rw [max_eq_left hxy, ← max_assoc, max_eq_right (hN.antitone hxy)]
  · rw [max_eq_right hyx, ← max_assoc, max_self]

private lemma drastic_sn_eval {N : I → I} (x y : I) :
    SNorm.drastic (N x) y =
      if N x = 0 then y else if y = 0 then N x else 1 := by
  classical
  simp only [SNorm.drastic_apply, min_eq_zero_iff]
  by_cases hNx : N x = 0
  · simp [hNx]
  · by_cases hy : y = 0
    · simp [hNx, hy]
    · simp [hNx, hy]

/-- **Theorem 2.5(ii)**: For the drastic t-conorm $S = S_D$ (`SNorm.drastic`) and any fuzzy
negation $N$, the $(S, N)$-implication $I_{S_D, N}(x, y) = S_D(N(x), y)$ satisfies `(IE)`. -/
theorem satisfiesIE_anImplication_drastic {N : I → I} (hN : IsFuzzyNegation N) :
    SatisfiesIE (anImplication SNorm.drastic N) := fun x y ↦ by
  simp only [anImplication_apply, drastic_sn_eval]
  by_cases hNx : N x = 0
  · by_cases hx : x = 0
    · rw [hx, hN.map_zero] at hNx
      exact False.elim (one_ne_zero hNx)
    · simp only [hNx, ↓reduceIte]
      by_cases hNy : N y = 0
      · simp [hNy, hNx]
      · simp [hNy, hx, hN.map_one]
  · simp only [hNx, ↓reduceIte]
    by_cases hy : y = 0
    · subst hy
      simp only [hN.map_zero, one_ne_zero, ↓reduceIte]
      by_cases hx : x = 0
      · subst hx
        simp [hN.map_zero, hN.map_one]
      · simp [hx, hN.map_one]
    · simp only [hy, ↓reduceIte]
      by_cases hNy : N y = 0
      · simp [hNy]
      · by_cases hx : x = 0
        · subst hx
          simp [hNy]
        · simp [hNy, hx, hN.map_one]

/-- **Theorem 2.5(iii)**: If $(S, N)$ satisfies the law of excluded middle $S(N(x), x) = 1$ for
all $x \in [0, 1]$, then the $(S, N)$-implication $I_{S, N}$ satisfies `(IE)`. -/
theorem satisfiesIE_anImplication_of_lem (S : SNorm) {N : I → I} (hN : IsFuzzyNegation N)
    (hlem : ∀ x : I, S (N x) x = 1) : SatisfiesIE (anImplication S N) :=
  satisfiesIE_of_hasIdentityPrinciple_of_hasLeftNeutrality
    (S.isFuzzyImplication_anImplication hN) (fun x ↦ hlem x)
    (S.hasLeftNeutrality_anImplication hN)

/-- **Theorem 2.5** (`thm_S,N imp cases_FE`): Let $I$ be an $(S, N)$-implication defined from a
t-conorm $S$ and a fuzzy negation $N$. If $S = S_{\mathbf{M}}$ (`SNorm.godel`), $S = S_D$
(`SNorm.drastic`), or $S(N(x), x) = 1$ for all $x \in [0, 1]$, then $I$ satisfies `(IE)`. -/
theorem thm_SN_imp_cases_FE (S : SNorm) {N : I → I} (hN : IsFuzzyNegation N)
    (hcase : S = SNorm.godel ∨ S = SNorm.drastic ∨ ∀ x : I, S (N x) x = 1) :
    SatisfiesIE (anImplication S N) := by
  rcases hcase with rfl | rfl | hlem
  · exact satisfiesIE_anImplication_godel hN
  · exact satisfiesIE_anImplication_drastic hN
  · exact satisfiesIE_anImplication_of_lem S hN hlem

/-- The piecewise formula displayed in the proof of Theorem 2.5(ii) (`NRV_IE.tex`,
lines 259–263). -/
@[expose] noncomputable def drasticSNPiecewise (N : I → I) (x y : I) : I := by
  classical exact if x = 1 then y else if y = 0 then N x else 1

/-- Evaluation formula for `drasticSNPiecewise`. -/
@[simp] lemma drasticSNPiecewise_apply (N : I → I) (x y : I)
    [Decidable (x = 1)] [Decidable (y = 0)] :
    drasticSNPiecewise N x y = if x = 1 then y else if y = 0 then N x else 1 := by
  dsimp only [drasticSNPiecewise]; split_ifs <;> rfl

/-- The piecewise formula in the proof of Theorem 2.5(ii) agrees with $I_{S_D, N}$ when $N$ is
non-vanishing ($N(x) = 0 \iff x = 1$). -/
theorem anImplication_drastic_eq_piecewise_of_nonVanishing {N : I → I} (hN : IsFuzzyNegation N)
    (hnv : ∀ x : I, N x = 0 → x = 1) :
    anImplication SNorm.drastic N = drasticSNPiecewise N := by
  classical funext x y
  rw [anImplication_apply, drastic_sn_eval, drasticSNPiecewise_apply]
  by_cases hx1 : x = 1
  · subst hx1; simp [hN.map_one]
  · have hNx : N x ≠ 0 := fun h ↦ hx1 (hnv x h)
    simp [hx1, hNx]

/-- Counterexample showing the intermediate piecewise formula in the proof of Theorem 2.5(ii) is
invalid for general (vanishing) fuzzy negations such as `godelFuzzyNegation`. -/
theorem not_anImplication_drastic_eq_piecewise_godel :
    anImplication SNorm.drastic godelFuzzyNegation halfUnitInterval halfUnitInterval ≠
      drasticSNPiecewise godelFuzzyNegation halfUnitInterval halfUnitInterval := by
  classical
  rw [anImplication_apply, drastic_sn_eval, drasticSNPiecewise_apply]
  simp [godelFuzzyNegation_apply, halfUnitInterval_ne_zero, halfUnitInterval_ne_one]

/-- Direct universal disproof of the intermediate piecewise formula claimed in the proof of
Theorem 2.5(ii) (`NRV_IE.tex`, lines 258–264) for arbitrary fuzzy negations. -/
theorem not_anImplication_drastic_eq_piecewise :
    ¬ ∀ (N : I → I), IsFuzzyNegation N →
      anImplication SNorm.drastic N = drasticSNPiecewise N := by
  intro h
  have heq := congrFun
    (congrFun (h godelFuzzyNegation isFuzzyNegation_godelFuzzyNegation) halfUnitInterval)
    halfUnitInterval
  exact not_anImplication_drastic_eq_piecewise_godel heq

end SNImplications

end Papers.arxiv_2012_15752
