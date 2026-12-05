module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "The achromatic number of
   $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd", arXiv:2009.06955,
   https://arxiv.org/abs/2009.06955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AchromaticInterpolation
public import Papers.arxiv_2009_06955.AuxiliaryBounds
public import Papers.arxiv_2009_06955.ForbiddenPathsCycles
public import Papers.arxiv_2009_06955.GraphComponents
public import Papers.arxiv_2009_06955.LowerBound
public import Papers.arxiv_2009_06955.MatrixProperties
public import Papers.arxiv_2009_06955.SmallComponents

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Theorem: $\mathrm{achr}(K_6 \square K_q) = 2q + 3$ for Odd $q \ge 41$

This module completes the formalization of Mirko Horňák, *"The achromatic number of
$K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"* (`arXiv:2009.06955`, Theorem 9),
proving that for every odd integer `q ≥ 41`, the achromatic number of the Cartesian product
$K_6 \square K_q$ equals $2q + 3$. All results are proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `chromaticNumber_completeGraph_six_boxProd_le`: $\chi(K_6 \square K_q) \le q$ for `6 ≤ q`.
- `not_hasC4Component_auxGraph`: Claim 11 in full generality, ruling out any `4`-cycle connected
  component in `auxGraph M`.
- `not_hasPathGeThreeComponent_auxGraph`: Claim 10 in full generality, ruling out any path
  connected component of order `p ≥ 3` in `auxGraph M`.
- `not_nonempty_completeColoringMatrix_two_mul_add_four`: nonexistence of a matrix in
  $\mathcal{M}(6, q, C)$ with `|C| = 2q + 4` when `q ≥ 41` is odd.
- `achromaticNumber_completeGraph_six_boxProd_eq`: Theorem 9, proving
  `achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q)) = ((2 * q + 3 : ℕ) : ℕ∞)`
  for odd `q ≥ 41`.
- `achromaticNumber_completeGraph_boxProd_eq_of_card_eq`: cardinality-polymorphic version for
  arbitrary finite vertex types `V, W` with `Fintype.card V = 6` and `Fintype.card W = q`.
- `nonempty_completeColoringMatrix_six_seven`: non-vacuity witness showing
  $\mathcal{M}(6, 7, C)$ is nonempty for `|C| = 17`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2009.06955`), Section 5 (Claims 10–11 and Theorem 9,
lines 295–302, 409–524, 560):
- Chromatic number upper bound $\chi(K_6 \square K_q) \le q$:
  `chromaticNumber_completeGraph_six_boxProd_le`.
- Claim 10 (`lines 409–470`): `not_hasPathGeThreeComponent_auxGraph`.
- Claim 11 (`lines 474–524`): `not_hasC4Component_auxGraph`.
- Contradiction from `M ∈ M(6, q, C)` with `|C| = 2q + 4` (`lines 300–302, 560`):
  `not_nonempty_completeColoringMatrix_two_mul_add_four`.
- Theorem 9 (`lines 295–297, 560`):
  `achromaticNumber_completeGraph_six_boxProd_eq` and
  `achromaticNumber_completeGraph_boxProd_eq_of_card_eq`.
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

/-! ### 1. Chromatic Number Upper Bound on $K_6 \square K_q$ -/

section ChromaticBound

private lemma mod_eq_of_lt_two_mul {x q : ℕ} (hx : x < 2 * q) :
    x % q = if x < q then x else x - q := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hsum : x = (x - q) + q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- For `6 ≤ q`, the Cartesian product `K_6 □ K_q` is properly `q`-colorable via `(i, j) ↦ (i + j)
mod q`, so its chromatic number is at most `q`. -/
theorem chromaticNumber_completeGraph_six_boxProd_le {q : ℕ} (hq : 6 ≤ q) :
    (completeGraph (Fin 6) □ completeGraph (Fin q)).chromaticNumber ≤ q := by
  refine chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk
    (fun v ↦ ⟨(v.1.val + v.2.val) % q, Nat.mod_lt _ (by omega)⟩) ?_⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj heq
  have hval : (i₁.val + j₁.val) % q = (i₂.val + j₂.val) % q := congrArg Fin.val heq
  rcases boxProd_adj.mp hadj with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
  · dsimp only at hval
    rw [mod_eq_of_lt_two_mul (by omega), mod_eq_of_lt_two_mul (by omega)] at hval
    have hne : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hi
    split_ifs at hval <;> omega
  · dsimp only at hval
    rw [mod_eq_of_lt_two_mul (by omega), mod_eq_of_lt_two_mul (by omega)] at hval
    have hne : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hj
    split_ifs at hval <;> omega

end ChromaticBound

/-! ### 2. Full Component Exclusions (Claims 10–11) and Nonexistence -/

section Nonexistence

private noncomputable def permOfSix (x₀ x₁ x₂ x₃ x₄ x₅ : Fin 6)
    (hinj : Function.Injective (fun i : Fin 6 ↦
      match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅)) :
    Equiv.Perm (Fin 6) :=
  Equiv.ofBijective
    (fun i : Fin 6 ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

/-- Claim 11 (`\label{noC4}`): when `q ≥ 41` is odd and `|C| = 2q + 4`, no connected component
of `auxGraph M` is a `4`-cycle. -/
theorem not_hasC4Component_auxGraph {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q) (hodd : Odd q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M) :
    ¬ HasC4Component (auxGraph M) := by
  rintro ⟨ρ, hcycle, hcut⟩
  let G' : SimpleGraph (Fin 6) := (auxGraph M).comap ρ
  by_cases h45 : G'.Adj 4 5
  · apply not_hasK2Component_auxGraph hq hodd hcard hM
    let τ : Equiv.Perm (Fin 6) := permOfSix 4 5 0 1 2 3 (by decide)
    refine ⟨τ.trans ρ, ?_, ?_⟩
    · change G'.Adj (τ 0) (τ 1)
      exact h45
    · intro i hi k hk
      change ¬ G'.Adj (τ i) (τ k)
      have hτi : 4 ≤ (τ i).val := by fin_cases i <;> simp at hi <;> decide
      have hτk : (τ k).val < 4 := by fin_cases k <;> simp at hk <;> decide
      exact fun hadj ↦ hcut (τ k) hτk (τ i) hτi hadj.symm
  · apply not_isC4PlusTwoK1_auxGraph hq hcard hM
    refine ⟨ρ, fun i k ↦ ?_⟩
    change G'.Adj i k ↔ _
    by_cases hi : i.val < 4
    · by_cases hk : k.val < 4
      · rw [hcycle i k hi hk]
        simp [hi, hk]
      · simp only [hk, and_false, false_and, iff_false]
        exact hcut i hi k (by omega)
    · simp only [hi, false_and, iff_false]
      by_cases hk : k.val < 4
      · exact fun hadj ↦ hcut k hk i (by omega) hadj.symm
      · have hi45 : i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
        have hk45 : k = 4 ∨ k = 5 := by fin_cases k <;> simp at hk ⊢
        rcases hi45 with rfl | rfl <;> rcases hk45 with rfl | rfl
        · exact SimpleGraph.irrefl _
        · exact h45
        · exact fun hadj ↦ h45 hadj.symm
        · exact SimpleGraph.irrefl _

private lemma hasK2_of_upper_edge {G' : SimpleGraph (Fin 6)}
    (hcut : ∀ i : Fin 6, i.val < 3 → ∀ k : Fin 6, 3 ≤ k.val → ¬ G'.Adj i k)
    {a b c : Fin 6} (ha : 3 ≤ a.val) (hb : 3 ≤ b.val)
    (hinj : Function.Injective (fun i : Fin 6 ↦
      match i with | 0 => a | 1 => b | 2 => c | 3 => 0 | 4 => 1 | 5 => 2))
    (hab : G'.Adj a b) (hac : ¬ G'.Adj a c) (hbc : ¬ G'.Adj b c) :
    HasK2Component G' := by
  let τ : Equiv.Perm (Fin 6) := permOfSix a b c 0 1 2 hinj
  refine ⟨τ, ?_, ?_⟩
  · change G'.Adj (τ 0) (τ 1)
    exact hab
  · intro i hi k hk
    change ¬ G'.Adj (τ i) (τ k)
    have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi ⊢
    have hk25 : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp at hk ⊢
    rcases hi01 with rfl | rfl <;> rcases hk25 with rfl | rfl | rfl | rfl
    all_goals dsimp only [τ, permOfSix, Equiv.ofBijective_apply]
    all_goals first
      | exact hac
      | exact hbc
      | exact fun hadj ↦ hcut 0 (by decide) a ha hadj.symm
      | exact fun hadj ↦ hcut 1 (by decide) a ha hadj.symm
      | exact fun hadj ↦ hcut 2 (by decide) a ha hadj.symm
      | exact fun hadj ↦ hcut 0 (by decide) b hb hadj.symm
      | exact fun hadj ↦ hcut 1 (by decide) b hb hadj.symm
      | exact fun hadj ↦ hcut 2 (by decide) b hb hadj.symm

private lemma isTwoP3_of_upper_path {G' : SimpleGraph (Fin 6)}
    (h012 : ∀ i k : Fin 6, i.val < 3 → k.val < 3 →
      (G'.Adj i k ↔ (i.val + 1 = k.val ∨ k.val + 1 = i.val)))
    (hcut : ∀ i : Fin 6, i.val < 3 → ∀ k : Fin 6, 3 ≤ k.val → ¬ G'.Adj i k)
    {a b c : Fin 6} (ha : a = 3 ∨ a = 4 ∨ a = 5) (hb : b = 3 ∨ b = 4 ∨ b = 5)
    (hc : c = 3 ∨ c = 4 ∨ c = 5)
    (hinj : Function.Injective (fun i : Fin 6 ↦
      match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => a | 4 => b | 5 => c))
    (hab : G'.Adj a b) (hbc : G'.Adj b c) (hac : ¬ G'.Adj a c) :
    IsTwoP3 G' := by
  let τ : Equiv.Perm (Fin 6) := permOfSix 0 1 2 a b c hinj
  have hτ_lt : ∀ i : Fin 6, i.val < 3 → τ i = i := by
    intro i hi
    fin_cases i <;> simp at hi ⊢ <;> rfl
  have ha3 : 3 ≤ a.val := by rcases ha with rfl | rfl | rfl <;> decide
  have hb3 : 3 ≤ b.val := by rcases hb with rfl | rfl | rfl <;> decide
  have hc3 : 3 ≤ c.val := by rcases hc with rfl | rfl | rfl <;> decide
  have hτ_ge : ∀ i : Fin 6, 3 ≤ i.val → 3 ≤ (τ i).val := by
    intro i hi
    have hi35 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
    rcases hi35 with rfl | rfl | rfl <;> assumption
  refine ⟨τ, fun i k ↦ ?_⟩
  change G'.Adj (τ i) (τ k) ↔ _
  by_cases hi : i.val < 3
  · by_cases hk : k.val < 3
    · rw [hτ_lt i hi, hτ_lt k hk, h012 i k hi hk]
      omega
    · rw [hτ_lt i hi]
      refine ⟨fun hadj ↦ absurd hadj (hcut i hi (τ k) (hτ_ge k (by omega))), ?_⟩
      omega
  · by_cases hk : k.val < 3
    · rw [hτ_lt k hk]
      refine ⟨fun hadj ↦ absurd hadj.symm (hcut k hk (τ i) (hτ_ge i (by omega))), ?_⟩
      omega
    · have hi35 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
      have hk35 : k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp at hk ⊢
      have hτ3 : τ 3 = a := Equiv.ofBijective_apply _ _ 3
      have hτ4 : τ 4 = b := Equiv.ofBijective_apply _ _ 4
      have hτ5 : τ 5 = c := Equiv.ofBijective_apply _ _ 5
      rcases hi35 with rfl | rfl | rfl <;> rcases hk35 with rfl | rfl | rfl
      all_goals
        simp only [hτ3, hτ4, hτ5]
        refine ⟨fun hadj ↦ ?_, fun hrhs ↦ ?_⟩
        · first
          | decide
          | exact absurd hadj (SimpleGraph.irrefl _)
          | exact absurd hadj hac
          | exact absurd hadj (fun h ↦ hac h.symm)
        · first
          | exact hab
          | exact hab.symm
          | exact hbc
          | exact hbc.symm
          | exact absurd hrhs (by decide)

/-- Claim 10 (`\label{noPn}`): when `q ≥ 41` is odd and `|C| = 2q + 4`, no connected component
of `auxGraph M` is a path of order at least `3`. -/
theorem not_hasPathGeThreeComponent_auxGraph {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q) (hodd : Odd q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M) :
    ¬ HasPathGeThreeComponent (auxGraph M) := by
  rintro ⟨ρ, p, hp3, hp6, hpath, hcut⟩
  let G' : SimpleGraph (Fin 6) := (auxGraph M).comap ρ
  have hp_cases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl
  · by_cases h34 : G'.Adj 3 4
    · by_cases h35 : G'.Adj 3 5
      · by_cases h45 : G'.Adj 4 5
        · apply not_hasK3Component_auxGraph hq hcard hM
          let τ : Equiv.Perm (Fin 6) := permOfSix 3 4 5 0 1 2 (by decide)
          refine ⟨τ.trans ρ, ?_, ?_, ?_, ?_⟩
          · change G'.Adj (τ 0) (τ 1); exact h34
          · change G'.Adj (τ 0) (τ 2); exact h35
          · change G'.Adj (τ 1) (τ 2); exact h45
          · intro i hi k hk
            change ¬ G'.Adj (τ i) (τ k)
            have hτi : 3 ≤ (τ i).val := by fin_cases i <;> simp at hi <;> decide
            have hτk : (τ k).val < 3 := by fin_cases k <;> simp at hk <;> decide
            exact fun hadj ↦ hcut (τ k) hτk (τ i) hτi hadj.symm
        · apply not_isTwoP3_auxGraph hq hcard hM
          obtain ⟨τ, hτ⟩ := isTwoP3_of_upper_path (G' := G') hpath hcut
            (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
            (by decide) h34.symm h35 h45
          exact ⟨τ.trans ρ, hτ⟩
      · by_cases h45 : G'.Adj 4 5
        · apply not_isTwoP3_auxGraph hq hcard hM
          obtain ⟨τ, hτ⟩ := isTwoP3_of_upper_path (G' := G') hpath hcut
            (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            (by decide) h34 h45 h35
          exact ⟨τ.trans ρ, hτ⟩
        · apply not_hasK2Component_auxGraph hq hodd hcard hM
          obtain ⟨τ, hτ1, hτ2⟩ := hasK2_of_upper_edge (G' := G') hcut
            (by decide) (by decide) (by decide) h34 h35 h45
          exact ⟨τ.trans ρ, hτ1, hτ2⟩
    · by_cases h35 : G'.Adj 3 5
      · by_cases h45 : G'.Adj 4 5
        · apply not_isTwoP3_auxGraph hq hcard hM
          obtain ⟨τ, hτ⟩ := isTwoP3_of_upper_path (G' := G') hpath hcut
            (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
            (by decide) h35 h45.symm h34
          exact ⟨τ.trans ρ, hτ⟩
        · apply not_hasK2Component_auxGraph hq hodd hcard hM
          obtain ⟨τ, hτ1, hτ2⟩ := hasK2_of_upper_edge (G' := G') hcut
            (by decide) (by decide) (by decide) h35 h34 (fun h ↦ h45 h.symm)
          exact ⟨τ.trans ρ, hτ1, hτ2⟩
      · by_cases h45 : G'.Adj 4 5
        · apply not_hasK2Component_auxGraph hq hodd hcard hM
          obtain ⟨τ, hτ1, hτ2⟩ := hasK2_of_upper_edge (G' := G') hcut
            (by decide) (by decide) (by decide) h45
            (fun h ↦ h34 h.symm) (fun h ↦ h35 h.symm)
          exact ⟨τ.trans ρ, hτ1, hτ2⟩
        · apply not_isSinglePath_auxGraph hq hcard hM
          refine ⟨ρ, 3, le_rfl, by omega, fun i k ↦ ?_⟩
          change G'.Adj i k ↔ _
          by_cases hi : i.val < 3
          · by_cases hk : k.val < 3
            · rw [hpath i k hi hk]; simp [hi, hk]
            · simp only [hk, and_false, false_and, iff_false]
              exact hcut i hi k (by omega)
          · simp only [hi, false_and, iff_false]
            by_cases hk : k.val < 3
            · exact fun hadj ↦ hcut k hk i (by omega) hadj.symm
            · have hi35 : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
              have hk35 : k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp at hk ⊢
              rcases hi35 with rfl | rfl | rfl <;> rcases hk35 with rfl | rfl | rfl
              all_goals first
                | exact SimpleGraph.irrefl _
                | exact h34 | exact h35 | exact h45
                | exact fun h ↦ h34 h.symm
                | exact fun h ↦ h35 h.symm
                | exact fun h ↦ h45 h.symm
  · by_cases h45 : G'.Adj 4 5
    · apply not_hasK2Component_auxGraph hq hodd hcard hM
      let τ : Equiv.Perm (Fin 6) := permOfSix 4 5 0 1 2 3 (by decide)
      refine ⟨τ.trans ρ, ?_, ?_⟩
      · change G'.Adj (τ 0) (τ 1); exact h45
      · intro i hi k hk
        change ¬ G'.Adj (τ i) (τ k)
        have hτi : 4 ≤ (τ i).val := by fin_cases i <;> simp at hi <;> decide
        have hτk : (τ k).val < 4 := by fin_cases k <;> simp at hk <;> decide
        exact fun hadj ↦ hcut (τ k) hτk (τ i) hτi hadj.symm
    · apply not_isSinglePath_auxGraph hq hcard hM
      refine ⟨ρ, 4, by omega, by omega, fun i k ↦ ?_⟩
      change G'.Adj i k ↔ _
      by_cases hi : i.val < 4
      · by_cases hk : k.val < 4
        · rw [hpath i k hi hk]; simp [hi, hk]
        · simp only [hk, and_false, false_and, iff_false]
          exact hcut i hi k (by omega)
      · simp only [hi, false_and, iff_false]
        by_cases hk : k.val < 4
        · exact fun hadj ↦ hcut k hk i (by omega) hadj.symm
        · have hi45 : i = 4 ∨ i = 5 := by fin_cases i <;> simp at hi ⊢
          have hk45 : k = 4 ∨ k = 5 := by fin_cases k <;> simp at hk ⊢
          rcases hi45 with rfl | rfl <;> rcases hk45 with rfl | rfl
          · exact SimpleGraph.irrefl _
          · exact h45
          · exact fun h ↦ h45 h.symm
          · exact SimpleGraph.irrefl _
  · apply not_isSinglePath_auxGraph hq hcard hM
    refine ⟨ρ, 5, by omega, by omega, fun i k ↦ ?_⟩
    change G'.Adj i k ↔ _
    by_cases hi : i.val < 5
    · by_cases hk : k.val < 5
      · rw [hpath i k hi hk]; simp [hi, hk]
      · simp only [hk, and_false, false_and, iff_false]
        exact hcut i hi k (by omega)
    · simp only [hi, false_and, iff_false]
      by_cases hk : k.val < 5
      · exact fun hadj ↦ hcut k hk i (by omega) hadj.symm
      · have hik : i = k := by ext; omega
        rw [hik]
        exact SimpleGraph.irrefl _
  · apply not_isSinglePath_auxGraph hq hcard hM
    refine ⟨ρ, 6, by omega, le_rfl, fun i k ↦ ?_⟩
    change G'.Adj i k ↔ _
    rw [hpath i k i.isLt k.isLt]
    simp [i.isLt, k.isLt]

/-- When `q ≥ 41` is odd and `|C| = 2q + 4`, no matrix `M : Matrix (Fin 6) (Fin q) C` belongs to
$\mathcal{M}(6, q, C)$. -/
theorem not_nonempty_completeColoringMatrix_two_mul_add_four {q : ℕ} {C : Type*} [Fintype C]
    (hq : 41 ≤ q) (hodd : Odd q) (hcard : Fintype.card C = 2 * q + 4)
    {M : Matrix (Fin 6) (Fin q) C} (hM : IsProperCompleteMatrix M) :
    False := by
  classical
  let G : SimpleGraph (Fin 6) := auxGraph M
  have hdeg : ∀ v : Fin 6, G.degree v ≤ 2 := max_degree_auxGraph_le_two hq hcard hM
  rcases classify_graph_six G hdeg with
    hedg | hk2 | hk3 | h2p3 | hpath | hc4 | hc5 | hc6
  · have hzero : ∀ i : Fin 6, rowCardOfFrq M 2 i = 0 := by
      intro i
      rw [rowCardOfFrq_two_eq_sum]
      refine sum_eq_zero fun k hk ↦ ?_
      have hik : i ≠ k := (mem_erase.mp hk).1.symm
      have hnadj : ¬ G.Adj i k := hedg i k
      rw [auxGraph_adj] at hnadj
      push Not at hnadj
      have h0 := hnadj hik
      omega
    have hsum := two_mul_cardColorSetOfFrq_two_eq_sum M
    simp_rw [hzero, sum_const_zero] at hsum
    have hc2_ge := three_mul_le_cardColorSetOfFrq_two (s := 4)
      (by omega) (by omega) hcard hM
    omega
  · exact not_hasK2Component_auxGraph hq hodd hcard hM hk2
  · exact not_hasK3Component_auxGraph hq hcard hM hk3
  · exact not_isTwoP3_auxGraph hq hcard hM h2p3
  · exact not_isSinglePath_auxGraph hq hcard hM hpath
  · exact not_isC4PlusTwoK1_auxGraph hq hcard hM hc4
  · exact not_isC5PlusK1_auxGraph hq hcard hM hc5
  · exact not_isC6_auxGraph hq hcard hM hc6

end Nonexistence

/-! ### 3. Main Theorem (`\label{main}`) and Non-Vacuity Witness -/

section MainResult

private lemma natCast_succ_le_of_not_le {n : ℕ} {x : ℕ∞} (h : ¬ x ≤ (n : ℕ∞)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe m =>
    rw [Nat.cast_le] at h ⊢
    omega

/-- **Theorem 9:** For every odd integer `q ≥ 41`,
$$\mathrm{achr}(K_6 \square K_q) = 2q + 3.$$ -/
theorem achromaticNumber_completeGraph_six_boxProd_eq {q : ℕ} (hq : 41 ≤ q) (hodd : Odd q) :
    achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q)) = ((2 * q + 3 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (achromaticNumber_completeGraph_six_boxProd_ge (by omega : 7 ≤ q) hodd)
  by_contra hnot_le
  have hge_four :
      ((2 * q + 4 : ℕ) : ℕ∞) ≤
        achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q)) :=
    natCast_succ_le_of_not_le hnot_le
  have hchi_le :
      (completeGraph (Fin 6) □ completeGraph (Fin q)).chromaticNumber ≤
        ((2 * q + 4 : ℕ) : ℕ∞) :=
    (chromaticNumber_completeGraph_six_boxProd_le (by omega : 6 ≤ q)).trans
      (Nat.cast_le.mpr (by omega))
  have hcol :
      CompleteColorable (completeGraph (Fin 6) □ completeGraph (Fin q)) (2 * q + 4) :=
    SimpleGraph.completeColorable_of_chromaticNumber_le_of_le_achromaticNumber
      hchi_le hge_four
  obtain ⟨⟨M, hM⟩⟩ :=
    (completeColorable_boxProd_iff_nonempty (by omega : 0 < 6) (by omega : 0 < q)).mp hcol
  exact not_nonempty_completeColoringMatrix_two_mul_add_four hq hodd (Fintype.card_fin _) hM

/-- Polymorphic version of Theorem 9 for arbitrary finite vertex types `V, W`
of cardinalities `6` and `q` (`q ≥ 41` odd). -/
theorem achromaticNumber_completeGraph_boxProd_eq_of_card_eq {V W : Type*} [Fintype V] [Fintype W]
    {q : ℕ} (hV : Fintype.card V = 6) (hW : Fintype.card W = q) (hq : 41 ≤ q) (hodd : Odd q) :
    achromaticNumber (completeGraph V □ completeGraph W) = ((2 * q + 3 : ℕ) : ℕ∞) := by
  let eV : V ≃ Fin 6 := Fintype.equivFinOfCardEq hV
  let eW : W ≃ Fin q := Fintype.equivFinOfCardEq hW
  let iso : (completeGraph V □ completeGraph W) ≃g
      (completeGraph (Fin 6) □ completeGraph (Fin q)) :=
    { toEquiv := eV.prodCongr eW
      map_rel_iff' := by
        intro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
        simp [eV.injective.eq_iff, eW.injective.eq_iff] }
  rw [SimpleGraph.Iso.achromaticNumber_eq iso]
  exact achromaticNumber_completeGraph_six_boxProd_eq hq hodd

/-- Non-vacuity witness: `CompleteColoringMatrix 6 7 (Fin 9 ⊕ (Fin 4 × Fin 2))` is inhabited,
confirming that the matrix class $\mathcal{M}(6, q, C)$ is non-degenerate. -/
theorem nonempty_completeColoringMatrix_six_seven :
    Nonempty (CompleteColoringMatrix 6 7 (Fin 9 ⊕ (Fin 4 × Fin 2))) :=
  ⟨⟨lowerBoundMatrix 2 le_rfl, isProperCompleteMatrix_lowerBoundMatrix 2 le_rfl⟩⟩

end MainResult

end Papers.arxiv_2009_06955
