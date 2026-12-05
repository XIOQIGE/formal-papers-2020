module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaira Hafeez, Rashid Farooq, "On energy
   ordering of vertex-disjoint bicyclic sidigraphs", arXiv:2004.04032 (v1),
   https://arxiv.org/abs/2004.04032. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04032.SidigraphEnergy

import Papers.arxiv_2004_04032.AnalyticLemmas

/-!
# Energy Ordering and Extremal Values for Mixed Even-Odd Cycle Pairs

This module formalizes Section 3.3 ("One cycle of odd length and one cycle of even length")
foundations of Hafeez and Farooq (`arXiv:2004.04032v1`), establishing monotonicity, chain
builders and their properties, and Theorem 3.27 extremal bounds for mixed pairs consisting of one
even directed cycle and one odd directed cycle. Diagonal ordering Lemmas 3.21–3.26 live in
`MixedCycleLemmas`, and Theorem 3.28 lives in `MixedCycleTheorem`.

## Main declarations

* **Mixed pair energies and monotonicity**: `mixedPosEnergy`, `mixedNegEnergy`,
  `mixed_cycleEnergy_eq`, `cycleEnergy_even_le_csc`, `posCycleEnergy_even_mod2_strictMono`,
  `posCycleEnergy_even_mod0_strictMono`, `negCycleEnergy_even_mod0_strictMono`,
  `negCycleEnergy_even_mod2_strictMono`, `mixed_posCycleEnergy_odd_strictMono`,
  `mixed_posCycleEnergy_odd_mono`, `mixed_pos_four_three_eq_two_three`,
  `mixed_neg_two_three_gt_neg_two_two`.
* **Parameterized progression and chain builders**: `stepAscDiagList`, `stepDescDiagList`,
  `stepDownFstList`, `stepDownSndList`, canonical complete-chain builders (`mixedPosChain*`,
  `mixedNegChain*`), `_def` unfolding lemmas, and chain-property theorems (`*_prop`).
* **Extremal bounds (Theorem 3.27)**: `mixed_extremal_max_le`, `mixed_extremal_min_le`,
  `mixed_extremal_le`.

## Source correspondence

* `main.tex` (Section 3.3, lines 854–857 and 1046–1057, `arXiv:2004.04032v1`):
  - Odd-cycle sign invariance (`E(D_n^s[r, n - r]) = E(D_n^s[r, \boldsymbol{n - r}])`):
    `mixed_cycleEnergy_eq`.
  - Theorem 3.27 (extremal mixed-cycle energy): `mixed_extremal_max_le`,
    `mixed_extremal_min_le`, `mixed_extremal_le`.

## Formalization notes

* **Theorem 3.27 `(ii)`** is mislabeled `(iii)` in `main.tex` (line 1051; labeled `(ii)` in the
  proof at line 1056), while minimal mixed-cycle energy is strictly characterized at
  `[\boldsymbol{2}, 3]` (`mixed_extremal_min_le`). Separately, in Theorem 3.28
  `(1)(ii)(a),(b)`, `(2)(ii)(a),(b)`, `(3)(ii)(a),(b)`, `E(D_n^s[4, 3]) = E(D_n^s[2, 3]) = 4`
  (`mixed_pos_four_three_eq_two_three`).
-/

@[expose] public section

open scoped Real

namespace Papers.arxiv_2004_04032

/-! ### Mixed-Cycle Pair Energies and Monotonicity Helpers -/

section Helpers

/-- Energy sum of a pair `(p.1, p.2)` with both cycles positive (`D_n^s[p.1, p.2]`). -/
noncomputable def mixedPosEnergy (p : ℕ × ℕ) : ℝ :=
  posCycleEnergy p.1 + posCycleEnergy p.2

/-- Definitional unfolding of `mixedPosEnergy`. -/
lemma mixedPosEnergy_def (p : ℕ × ℕ) :
    mixedPosEnergy p = posCycleEnergy p.1 + posCycleEnergy p.2 :=
  rfl

/-- Evaluation of `mixedPosEnergy` on an ordered pair `(a, b)`. -/
@[simp, grind =]
theorem mixedPosEnergy_pair (a b : ℕ) :
    mixedPosEnergy (a, b) = posCycleEnergy a + posCycleEnergy b :=
  rfl

/-- Energy sum of a pair `(p.1, p.2)` with both cycles negative (`D_n^s[\boldsymbol{p.1},
\boldsymbol{p.2}]`), agreeing with `D_n^s[\boldsymbol{p.1}, p.2]` when `p.2` is odd. -/
noncomputable def mixedNegEnergy (p : ℕ × ℕ) : ℝ :=
  negCycleEnergy p.1 + negCycleEnergy p.2

/-- Definitional unfolding of `mixedNegEnergy`. -/
lemma mixedNegEnergy_def (p : ℕ × ℕ) :
    mixedNegEnergy p = negCycleEnergy p.1 + negCycleEnergy p.2 :=
  rfl

/-- Evaluation of `mixedNegEnergy` on an ordered pair `(a, b)`. -/
@[simp, grind =]
theorem mixedNegEnergy_pair (a b : ℕ) :
    mixedNegEnergy (a, b) = negCycleEnergy a + negCycleEnergy b :=
  rfl

/-- Sign invariance of the odd cycle in any mixed cycle pair: `cycleEnergy p σ₁ + cycleEnergy q σ₂`
depends on `σ₁` only (equalling `mixedPosEnergy (p, q)` when `σ₁ = 1` and `mixedNegEnergy (p, q)`
when `σ₁ = -1`). -/
theorem mixed_cycleEnergy_eq {p q : ℕ} (hq : Odd q) (σ₁ σ₂ : ℤˣ) :
    cycleEnergy p σ₁ + cycleEnergy q σ₂ =
      (if σ₁ = 1 then posCycleEnergy p else negCycleEnergy p) + posCycleEnergy q := by
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq
  rcases Int.units_eq_one_or σ₂ with rfl | rfl
  · simp [cycleEnergy_def]
  · simp [cycleEnergy_def, negCycleEnergy_eq_posCycleEnergy_of_odd hq_odd]

/-- For an even cycle `2 ≤ p` and any sign `σ`, `cycleEnergy p σ ≤ 2 / sin(π / p)`. -/
theorem cycleEnergy_even_le_csc {p : ℕ} (hp2 : 2 ≤ p) (hp_even : Even p) (σ : ℤˣ) :
    cycleEnergy p σ ≤ 2 / Real.sin (Real.pi / p) := by
  have hmod : p % 4 = 0 ∨ p % 4 = 2 := by obtain ⟨k, rfl⟩ := hp_even; omega
  have hcot : 2 * Real.cot (Real.pi / (p : ℝ)) < 2 / Real.sin (Real.pi / (p : ℝ)) := by
    have h := cot_lt_inv_sin_of_ge_two (by exact_mod_cast hp2 : (2 : ℝ) ≤ p)
    have hrw : 2 / Real.sin (Real.pi / (p : ℝ)) = 2 * (1 / Real.sin (Real.pi / (p : ℝ))) := by
      ring
    linarith
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases hmod with h0 | h2
  · rw [cycleEnergy_one, posCycleEnergy_eq_cot_of_mod_four_eq_zero h0]; exact hcot.le
  · rw [cycleEnergy_one, posCycleEnergy_eq_csc_of_mod_four_eq_two h2]
  · rw [cycleEnergy_neg_one, negCycleEnergy_eq_csc_of_mod_four_eq_zero h0]
  · rw [cycleEnergy_neg_one, negCycleEnergy_eq_cot_of_mod_four_eq_two h2]; exact hcot.le

/-- `posCycleEnergy` is strictly increasing on even integers `r ≡ 2 (mod 4)` with `2 ≤ r`. -/
theorem posCycleEnergy_even_mod2_strictMono {r₁ r₂ : ℕ} (h₁ : r₁ % 4 = 2) (h₂ : r₂ % 4 = 2)
    (hr₁ : 2 ≤ r₁) (hlt : r₁ < r₂) : posCycleEnergy r₁ < posCycleEnergy r₂ := by
  rw [posCycleEnergy_eq_csc_of_mod_four_eq_two h₁, posCycleEnergy_eq_csc_of_mod_four_eq_two h₂]
  have h := inv_sin_pi_div_strictMonoOn (by exact_mod_cast hr₁ : (2 : ℝ) ≤ r₁)
    (by exact_mod_cast (hr₁.trans hlt.le) : (2 : ℝ) ≤ r₂) (by exact_mod_cast hlt)
  linarith [show 2 / Real.sin (Real.pi / r₁) = 2 * (1 / Real.sin (Real.pi / r₁)) by ring,
    show 2 / Real.sin (Real.pi / r₂) = 2 * (1 / Real.sin (Real.pi / r₂)) by ring]

/-- `posCycleEnergy` is strictly increasing on even integers `r ≡ 0 (mod 4)` with `4 ≤ r`. -/
theorem posCycleEnergy_even_mod0_strictMono {r₁ r₂ : ℕ} (h₁ : r₁ % 4 = 0) (h₂ : r₂ % 4 = 0)
    (hr₁ : 4 ≤ r₁) (hlt : r₁ < r₂) : posCycleEnergy r₁ < posCycleEnergy r₂ := by
  rw [posCycleEnergy_eq_cot_of_mod_four_eq_zero h₁, posCycleEnergy_eq_cot_of_mod_four_eq_zero h₂]
  linarith [cot_pi_div_strictMonoOn (by exact_mod_cast (by omega : 2 ≤ r₁) : (2 : ℝ) ≤ r₁)
    (by exact_mod_cast (by omega : 2 ≤ r₂) : (2 : ℝ) ≤ r₂) (by exact_mod_cast hlt)]

/-- `negCycleEnergy` is strictly increasing on even integers `r ≡ 0 (mod 4)` with `4 ≤ r`. -/
theorem negCycleEnergy_even_mod0_strictMono {r₁ r₂ : ℕ} (h₁ : r₁ % 4 = 0) (h₂ : r₂ % 4 = 0)
    (hr₁ : 4 ≤ r₁) (hlt : r₁ < r₂) : negCycleEnergy r₁ < negCycleEnergy r₂ := by
  rw [negCycleEnergy_eq_csc_of_mod_four_eq_zero h₁, negCycleEnergy_eq_csc_of_mod_four_eq_zero h₂]
  have h := inv_sin_pi_div_strictMonoOn (by exact_mod_cast (by omega : 2 ≤ r₁) : (2 : ℝ) ≤ r₁)
    (by exact_mod_cast (by omega : 2 ≤ r₂) : (2 : ℝ) ≤ r₂) (by exact_mod_cast hlt)
  linarith [show 2 / Real.sin (Real.pi / r₁) = 2 * (1 / Real.sin (Real.pi / r₁)) by ring,
    show 2 / Real.sin (Real.pi / r₂) = 2 * (1 / Real.sin (Real.pi / r₂)) by ring]

/-- `negCycleEnergy` is strictly increasing on even integers `r ≡ 2 (mod 4)` with `2 ≤ r`. -/
theorem negCycleEnergy_even_mod2_strictMono {r₁ r₂ : ℕ} (h₁ : r₁ % 4 = 2) (h₂ : r₂ % 4 = 2)
    (hr₁ : 2 ≤ r₁) (hlt : r₁ < r₂) : negCycleEnergy r₁ < negCycleEnergy r₂ := by
  rw [negCycleEnergy_eq_cot_of_mod_four_eq_two h₁, negCycleEnergy_eq_cot_of_mod_four_eq_two h₂]
  linarith [cot_pi_div_strictMonoOn (by exact_mod_cast hr₁ : (2 : ℝ) ≤ r₁)
    (by exact_mod_cast (hr₁.trans hlt.le) : (2 : ℝ) ≤ r₂) (by exact_mod_cast hlt)]

/-- `posCycleEnergy` is strictly increasing on odd natural numbers `≥ 1`. -/
theorem mixed_posCycleEnergy_odd_strictMono {r₁ r₂ : ℕ} (h₁ : Odd r₁) (h₂ : Odd r₂)
    (hr₁ : 1 ≤ r₁) (hlt : r₁ < r₂) : posCycleEnergy r₁ < posCycleEnergy r₂ := by
  rw [posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp h₁),
    posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp h₂)]
  exact inv_sin_pi_div_two_mul_strictMonoOn (by exact_mod_cast hr₁ : (1 : ℝ) ≤ r₁)
    (by exact_mod_cast (hr₁.trans hlt.le) : (1 : ℝ) ≤ r₂) (by exact_mod_cast hlt)

/-- `posCycleEnergy` is monotone on odd natural numbers `≥ 1`. -/
theorem mixed_posCycleEnergy_odd_mono {r₁ r₂ : ℕ} (h₁ : Odd r₁) (h₂ : Odd r₂)
    (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) : posCycleEnergy r₁ ≤ posCycleEnergy r₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  · exact (mixed_posCycleEnergy_odd_strictMono h₁ h₂ hr₁ hlt).le

/-- For every even integer `2 ≤ p`, `2 ≤ posCycleEnergy p`. -/
theorem posCycleEnergy_even_ge_two {p : ℕ} (hp2 : 2 ≤ p) (hp_even : Even p) :
    2 ≤ posCycleEnergy p := by
  rcases show p % 4 = 0 ∨ p % 4 = 2 by obtain ⟨k, rfl⟩ := hp_even; omega with h0 | h2
  · rcases show p = 4 ∨ 4 < p by omega with rfl | hlt
    · simp
    · exact posCycleEnergy_four.symm ▸
        (posCycleEnergy_even_mod0_strictMono (by decide) h0 (by decide) hlt).le
  · rcases show p = 2 ∨ 2 < p by omega with rfl | hlt
    · simp
    · exact posCycleEnergy_two.symm ▸
        (posCycleEnergy_even_mod2_strictMono (by decide) h2 (by decide) hlt).le

/-- For every even integer `4 ≤ p`, `0 < negCycleEnergy p`. -/
theorem negCycleEnergy_even_pos {p : ℕ} (hp4 : 4 ≤ p) (hp_even : Even p) :
    0 < negCycleEnergy p := by
  rcases show p % 4 = 0 ∨ p % 4 = 2 by obtain ⟨k, rfl⟩ := hp_even; omega with h0 | h2
  · rcases show p = 4 ∨ 4 < p by omega with rfl | hlt
    · rw [negCycleEnergy_four]; positivity
    · have h4 : 0 < negCycleEnergy 4 := by rw [negCycleEnergy_four]; positivity
      exact h4.trans (negCycleEnergy_even_mod0_strictMono (by decide) h0 (by decide) hlt)
  · exact negCycleEnergy_two ▸
      negCycleEnergy_even_mod2_strictMono (by decide) h2 (by decide) (by omega)

/-- Equality `E(C_4) + E(C_3) = E(C_2) + E(C_3) = 4`, refuting strict `>` between `(4, 3)` and
`(2, 3)` in positive mixed-cycle chains. -/
theorem mixed_pos_four_three_eq_two_three :
    mixedPosEnergy (4, 3) = mixedPosEnergy (2, 3) ∧
      ¬ (mixedPosEnergy (4, 3) > mixedPosEnergy (2, 3)) := by
  have heq : mixedPosEnergy (4, 3) = mixedPosEnergy (2, 3) := by simp
  exact ⟨heq, fun hgt ↦ hgt.ne' heq⟩

/-- Strict decrease from `[2⁻, 3⁻]` to `[2⁻, 2⁻]` (noting `(2, 2)` consists of two even cycles). -/
theorem mixed_neg_two_three_gt_neg_two_two :
    mixedNegEnergy (2, 3) > mixedNegEnergy (2, 2) := by simp

private lemma nat_le_cast_sub_two {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n - 2) :
    (r : ℝ) ≤ (n : ℝ) - 2 := by
  have h : (r : ℝ) ≤ (n - 2 : ℕ) := by exact_mod_cast hr
  rwa [Nat.cast_sub hn] at h

private lemma csc_mix_eval_pos_mod2 {n r : ℕ} (hn : Odd n) (hr : r % 4 = 2) (hle : r ≤ n) :
    mixedPosEnergy (r, n - r) =
      2 / Real.sin (Real.pi / (r : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r))) := by
  have hnr_odd : (n - r) % 2 = 1 := by obtain ⟨a, ha⟩ := hn; omega
  rw [mixedPosEnergy_pair, posCycleEnergy_eq_csc_of_mod_four_eq_two hr,
    posCycleEnergy_eq_csc_of_odd hnr_odd, Nat.cast_sub hle]

private lemma csc_mix_eval_neg_mod0 {n r : ℕ} (hn : Odd n) (hr : r % 4 = 0) (hle : r ≤ n) :
    mixedNegEnergy (r, n - r) =
      2 / Real.sin (Real.pi / (r : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r))) := by
  have hnr_odd : (n - r) % 2 = 1 := by obtain ⟨a, ha⟩ := hn; omega
  rw [mixedNegEnergy_pair, negCycleEnergy_eq_csc_of_mod_four_eq_zero hr,
    negCycleEnergy_eq_csc_of_odd hnr_odd, Nat.cast_sub hle]

private lemma cot_mix_eval_pos_mod0 {n r : ℕ} (hn : Odd n) (hr : r % 4 = 0) (hle : r ≤ n) :
    mixedPosEnergy (r, n - r) =
      2 * Real.cot (Real.pi / (r : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r))) := by
  have hnr_odd : (n - r) % 2 = 1 := by obtain ⟨a, ha⟩ := hn; omega
  rw [mixedPosEnergy_pair, posCycleEnergy_eq_cot_of_mod_four_eq_zero hr,
    posCycleEnergy_eq_csc_of_odd hnr_odd, Nat.cast_sub hle]

private lemma cot_mix_eval_neg_mod2 {n r : ℕ} (hn : Odd n) (hr : r % 4 = 2) (hle : r ≤ n) :
    mixedNegEnergy (r, n - r) =
      2 * Real.cot (Real.pi / (r : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r))) := by
  have hnr_odd : (n - r) % 2 = 1 := by obtain ⟨a, ha⟩ := hn; omega
  rw [mixedNegEnergy_pair, negCycleEnergy_eq_cot_of_mod_four_eq_two hr,
    negCycleEnergy_eq_csc_of_odd hnr_odd, Nat.cast_sub hle]

private lemma nat_csc_mix_anti {n r₁ r₂ : ℕ} (hn : 5 < n) (hr₁ : 2 ≤ r₁)
    (hr₂ : 3 * r₂ ≤ 2 * n) (hlt : r₁ < r₂) :
    2 / Real.sin (Real.pi / (r₂ : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r₂))) <
      2 / Real.sin (Real.pi / (r₁ : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r₁))) :=
  (lemn2_part2_of_six_le (by exact_mod_cast (by omega : 6 ≤ n))).1
    ⟨by exact_mod_cast hr₁,
      by linarith [show (3 * r₁ : ℝ) ≤ 2 * n by exact_mod_cast (by omega : 3 * r₁ ≤ 2 * n)]⟩
    ⟨by exact_mod_cast (by omega : 2 ≤ r₂),
      by linarith [show (3 * r₂ : ℝ) ≤ 2 * n by exact_mod_cast hr₂]⟩
    (by exact_mod_cast hlt)

private lemma nat_csc_mix_mono {n r₁ r₂ : ℕ} (hn : 5 < n) (hr₁ : 2 * n ≤ 3 * r₁)
    (hr₂ : r₂ ≤ n - 2) (hlt : r₁ < r₂) :
    2 / Real.sin (Real.pi / (r₁ : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r₁))) <
      2 / Real.sin (Real.pi / (r₂ : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r₂))) :=
  (lemn2_part2_of_six_le (by exact_mod_cast (by omega : 6 ≤ n))).2
    ⟨by linarith [show 2 * (n : ℝ) ≤ 3 * r₁ by exact_mod_cast hr₁],
      nat_le_cast_sub_two (by omega) (by omega)⟩
    ⟨by linarith [show 2 * (n : ℝ) ≤ 3 * r₂ by exact_mod_cast (by omega : 2 * n ≤ 3 * r₂)],
      nat_le_cast_sub_two (by omega) hr₂⟩
    (by exact_mod_cast hlt)

private lemma nat_cot_mix_mono {n r₁ r₂ : ℕ} (hn : 5 < n) (hr₁ : 2 ≤ r₁)
    (hr₂ : r₂ ≤ n - 2) (hlt : r₁ < r₂) :
    2 * Real.cot (Real.pi / (r₁ : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r₁))) <
      2 * Real.cot (Real.pi / (r₂ : ℝ)) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - r₂))) :=
  lemn3
    ⟨by exact_mod_cast hr₁, nat_le_cast_sub_two (by omega) (by omega)⟩
    ⟨by exact_mod_cast (by omega : 2 ≤ r₂), nat_le_cast_sub_two (by omega) hr₂⟩
    (by exact_mod_cast hlt)

/-- For odd `5 < n`, `r ↦ mixedPosEnergy (r, n - r)` is strictly decreasing on
`{r | r % 4 = 2 ∧ 2 ≤ r ∧ 3 * r ≤ 2 * n}`. -/
theorem mixedPosEnergy_mod2_strictAntiOn {n : ℕ} (hn : 5 < n) (ho : Odd n) :
    StrictAntiOn (fun r : ℕ ↦ mixedPosEnergy (r, n - r))
      {r : ℕ | r % 4 = 2 ∧ 2 ≤ r ∧ 3 * r ≤ 2 * n} := by
  intro r₁ ⟨h1, lo1, _⟩ r₂ ⟨h2, _, hi2⟩ hlt
  dsimp only; rw [csc_mix_eval_pos_mod2 ho h1 (by omega), csc_mix_eval_pos_mod2 ho h2 (by omega)]
  exact nat_csc_mix_anti hn lo1 hi2 hlt

/-- For odd `5 < n`, `r ↦ mixedPosEnergy (r, n - r)` is strictly increasing on
`{r | r % 4 = 2 ∧ 2 * n ≤ 3 * r ∧ r ≤ n - 2}`. -/
theorem mixedPosEnergy_mod2_strictMonoOn {n : ℕ} (hn : 5 < n) (ho : Odd n) :
    StrictMonoOn (fun r : ℕ ↦ mixedPosEnergy (r, n - r))
      {r : ℕ | r % 4 = 2 ∧ 2 * n ≤ 3 * r ∧ r ≤ n - 2} := by
  intro r₁ ⟨h1, lo1, _⟩ r₂ ⟨h2, _, hi2⟩ hlt
  dsimp only; rw [csc_mix_eval_pos_mod2 ho h1 (by omega), csc_mix_eval_pos_mod2 ho h2 (by omega)]
  exact nat_csc_mix_mono hn lo1 hi2 hlt

/-- For odd `5 < n`, `r ↦ mixedPosEnergy (r, n - r)` is strictly increasing on
`{r | r % 4 = 0 ∧ 4 ≤ r ∧ r ≤ n - 2}`. -/
theorem mixedPosEnergy_mod0_strictMonoOn {n : ℕ} (hn : 5 < n) (ho : Odd n) :
    StrictMonoOn (fun r : ℕ ↦ mixedPosEnergy (r, n - r))
      {r : ℕ | r % 4 = 0 ∧ 4 ≤ r ∧ r ≤ n - 2} := by
  intro r₁ ⟨h1, lo1, _⟩ r₂ ⟨h2, _, hi2⟩ hlt
  dsimp only; rw [cot_mix_eval_pos_mod0 ho h1 (by omega), cot_mix_eval_pos_mod0 ho h2 (by omega)]
  exact nat_cot_mix_mono hn (by omega) hi2 hlt

/-- For odd `5 < n`, `r ↦ mixedNegEnergy (r, n - r)` is strictly decreasing on
`{r | r % 4 = 0 ∧ 4 ≤ r ∧ 3 * r ≤ 2 * n}`. -/
theorem mixedNegEnergy_mod0_strictAntiOn {n : ℕ} (hn : 5 < n) (ho : Odd n) :
    StrictAntiOn (fun r : ℕ ↦ mixedNegEnergy (r, n - r))
      {r : ℕ | r % 4 = 0 ∧ 4 ≤ r ∧ 3 * r ≤ 2 * n} := by
  intro r₁ ⟨h1, lo1, _⟩ r₂ ⟨h2, _, hi2⟩ hlt
  dsimp only; rw [csc_mix_eval_neg_mod0 ho h1 (by omega), csc_mix_eval_neg_mod0 ho h2 (by omega)]
  exact nat_csc_mix_anti hn (by omega) hi2 hlt

/-- For odd `5 < n`, `r ↦ mixedNegEnergy (r, n - r)` is strictly increasing on
`{r | r % 4 = 0 ∧ 2 * n ≤ 3 * r ∧ r ≤ n - 2}`. -/
theorem mixedNegEnergy_mod0_strictMonoOn {n : ℕ} (hn : 5 < n) (ho : Odd n) :
    StrictMonoOn (fun r : ℕ ↦ mixedNegEnergy (r, n - r))
      {r : ℕ | r % 4 = 0 ∧ 2 * n ≤ 3 * r ∧ r ≤ n - 2} := by
  intro r₁ ⟨h1, lo1, _⟩ r₂ ⟨h2, _, hi2⟩ hlt
  dsimp only; rw [csc_mix_eval_neg_mod0 ho h1 (by omega), csc_mix_eval_neg_mod0 ho h2 (by omega)]
  exact nat_csc_mix_mono hn lo1 hi2 hlt

/-- For odd `5 < n`, `r ↦ mixedNegEnergy (r, n - r)` is strictly increasing on
`{r | r % 4 = 2 ∧ 2 ≤ r ∧ r ≤ n - 2}`. -/
theorem mixedNegEnergy_mod2_strictMonoOn {n : ℕ} (hn : 5 < n) (ho : Odd n) :
    StrictMonoOn (fun r : ℕ ↦ mixedNegEnergy (r, n - r))
      {r : ℕ | r % 4 = 2 ∧ 2 ≤ r ∧ r ≤ n - 2} := by
  intro r₁ ⟨h1, lo1, _⟩ r₂ ⟨h2, _, hi2⟩ hlt
  dsimp only; rw [cot_mix_eval_neg_mod2 ho h1 (by omega), cot_mix_eval_neg_mod2 ho h2 (by omega)]
  exact nat_cot_mix_mono hn lo1 hi2 hlt

end Helpers

/-! ### Parameterized Progression Lists and Chain Builders -/

section ChainBuilders

private lemma isChain_gt_append {l₁ l₂ : List ℝ} (h₁ : l₁.IsChain (· > ·))
    (h₂ : l₂.IsChain (· > ·)) (hjoin : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a > b) :
    (l₁ ++ l₂).IsChain (· > ·) :=
  List.isChain_append.mpr ⟨h₁, h₂, hjoin⟩

private lemma isChain_ge_append {l₁ l₂ : List ℝ} (h₁ : l₁.IsChain (· ≥ ·))
    (h₂ : l₂.IsChain (· ≥ ·)) (hjoin : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a ≥ b) :
    (l₁ ++ l₂).IsChain (· ≥ ·) :=
  List.isChain_append.mpr ⟨h₁, h₂, hjoin⟩

private lemma isChain_gt_to_ge {l : List ℝ} (h : l.IsChain (· > ·)) : l.IsChain (· ≥ ·) :=
  h.imp fun _ _ hgt ↦ hgt.le

private lemma isChain_gt_map_range {k : ℕ} {g : ℕ → ℝ}
    (hstep : ∀ i : ℕ, i + 1 < k → g (i + 1) < g i) :
    ((List.range k).map g).IsChain (· > ·) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    refine isChain_gt_append (ih fun i hi ↦ hstep i (by omega)) (List.IsChain.singleton _) ?_
    intro a ha b hb
    rcases k with _ | m
    · simp at ha
    · have ha' : g m = a := by simpa [List.range_succ] using ha
      have hb' : g (m + 1) = b := by simpa using hb
      rw [← ha', ← hb']
      exact hstep m (Nat.lt_succ_self (m + 1))

private lemma getLast?_map_range {α : Type*} (k : ℕ) (hk : 0 < k) (g : ℕ → α) :
    ((List.range k).map g).getLast? = some (g (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [List.range_succ]

private lemma map_getLast? {α β : Type*} (l : List α) (f : α → β) :
    (l.map f).getLast? = l.getLast?.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t with | nil => rfl | cons b u => simpa using ih

private lemma isChain_gt_pair_append_opt (E : ℕ × ℕ → ℝ) {l₁ l₂ : List (ℕ × ℕ)}
    (h₁ : (l₁.map E).IsChain (· > ·)) (h₂ : (l₂.map E).IsChain (· > ·))
    (hjoin : ∀ p₁ ∈ l₁.getLast?, ∀ p₂ ∈ l₂.head?, E p₂ < E p₁) :
    ((l₁ ++ l₂).map E).IsChain (· > ·) := by
  rw [List.map_append]
  refine isChain_gt_append h₁ h₂ fun a ha b hb ↦ ?_
  rw [map_getLast?] at ha
  rw [List.head?_map] at hb
  rcases Option.mem_map.mp ha with ⟨p₁, hp₁, rfl⟩
  rcases Option.mem_map.mp hb with ⟨p₂, hp₂, rfl⟩
  exact hjoin p₁ hp₁ p₂ hp₂

private lemma odd_sub_even {n p : ℕ} (ho : Odd n) (hp : p % 2 = 0) (hle : p ≤ n) :
    Odd (n - p) := by
  obtain ⟨a, ha⟩ := ho
  have hpeq : p = 2 * (p / 2) := by omega
  exact ⟨a - p / 2, by omega⟩

private lemma three_le_odd_sub {n p : ℕ} (ho : Odd n) (hp : p % 2 = 0) (hle : p ≤ n - 2)
    (hn5 : 5 ≤ n) : 3 ≤ n - p := by
  obtain ⟨a, ha⟩ := ho
  have hpeq : p = 2 * (p / 2) := by omega
  omega

/-- Ascending step-4 diagonal pair progression `[(r₀, n - r₀), (r₀ + 4, n - (r₀ + 4)), ...]`
of length `count`. -/
def stepAscDiagList (r₀ n count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun i ↦ (r₀ + 4 * i, n - (r₀ + 4 * i))

/-- Descending step-4 diagonal pair progression `[(r₀, n - r₀), (r₀ - 4, n - (r₀ - 4)), ...]`
of length `count`. -/
def stepDescDiagList (r₀ n count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun i ↦ (r₀ - 4 * i, n - (r₀ - 4 * i))

/-- Descending step-4 first-coordinate pair progression `[(r₀, q), (r₀ - 4, q), ...]`
of length `count`. -/
def stepDownFstList (r₀ q count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun i ↦ (r₀ - 4 * i, q)

/-- Descending step-2 second-coordinate pair progression `[(p, q₀), (p, q₀ - 2), ...]`
of length `count`. -/
def stepDownSndList (p q₀ count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun i ↦ (p, q₀ - 2 * i)

/-- Zero-count `stepDownFstList` is empty. -/
@[simp]
theorem stepDownFstList_zero (r₀ q : ℕ) : stepDownFstList r₀ q 0 = [] := rfl

/-- Zero-count `stepDownSndList` is empty. -/
@[simp]
theorem stepDownSndList_zero (p q₀ : ℕ) : stepDownSndList p q₀ 0 = [] := rfl

/-- Positive-count `stepDownFstList` is nonempty. -/
theorem stepDownFstList_ne_nil {r₀ q count : ℕ} (hc : 0 < count) :
    stepDownFstList r₀ q count ≠ [] := by
  intro h; have := congrArg List.length h; simp [stepDownFstList] at this; omega

/-- Positive-count `stepDownSndList` is nonempty. -/
theorem stepDownSndList_ne_nil {p q₀ count : ℕ} (hc : 0 < count) :
    stepDownSndList p q₀ count ≠ [] := by
  intro h; have := congrArg List.length h; simp [stepDownSndList] at this; omega

/-- Initial pair `(r₀, n - r₀)` of `stepAscDiagList` when `0 < count`. -/
theorem stepAscDiagList_head? {r₀ n count : ℕ} (hc : 0 < count) :
    (stepAscDiagList r₀ n count).head? = some (r₀, n - r₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp [stepAscDiagList, List.range_succ_eq_map]

/-- Final pair of `stepAscDiagList` when `0 < count`. -/
theorem stepAscDiagList_getLast? {r₀ n count : ℕ} (hc : 0 < count) :
    (stepAscDiagList r₀ n count).getLast? =
      some (r₀ + 4 * (count - 1), n - (r₀ + 4 * (count - 1))) := by
  rw [stepAscDiagList, getLast?_map_range _ hc]

/-- Initial pair `(r₀, n - r₀)` of `stepDescDiagList` when `0 < count`. -/
theorem stepDescDiagList_head? {r₀ n count : ℕ} (hc : 0 < count) :
    (stepDescDiagList r₀ n count).head? = some (r₀, n - r₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp [stepDescDiagList, List.range_succ_eq_map]

/-- Final pair of `stepDescDiagList` when `0 < count`. -/
theorem stepDescDiagList_getLast? {r₀ n count : ℕ} (hc : 0 < count) :
    (stepDescDiagList r₀ n count).getLast? =
      some (r₀ - 4 * (count - 1), n - (r₀ - 4 * (count - 1))) := by
  rw [stepDescDiagList, getLast?_map_range _ hc]

/-- Initial pair `(r₀, q)` of `stepDownFstList` when `0 < count`. -/
theorem stepDownFstList_head? {r₀ q count : ℕ} (hc : 0 < count) :
    (stepDownFstList r₀ q count).head? = some (r₀, q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp [stepDownFstList, List.range_succ_eq_map]

/-- Final pair of `stepDownFstList` when `0 < count`. -/
theorem stepDownFstList_getLast? {r₀ q count : ℕ} (hc : 0 < count) :
    (stepDownFstList r₀ q count).getLast? = some (r₀ - 4 * (count - 1), q) := by
  rw [stepDownFstList, getLast?_map_range _ hc]

/-- Initial pair `(p, q₀)` of `stepDownSndList` when `0 < count`. -/
theorem stepDownSndList_head? {p q₀ count : ℕ} (hc : 0 < count) :
    (stepDownSndList p q₀ count).head? = some (p, q₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp [stepDownSndList, List.range_succ_eq_map]

/-- Final pair of `stepDownSndList` when `0 < count`. -/
theorem stepDownSndList_getLast? {p q₀ count : ℕ} (hc : 0 < count) :
    (stepDownSndList p q₀ count).getLast? = some (p, q₀ - 2 * (count - 1)) := by
  rw [stepDownSndList, getLast?_map_range _ hc]

/-- Congruence-4 membership criterion for `stepAscDiagList`. -/
theorem mem_stepAscDiagList_of_mod {r₀ r₁ n p : ℕ} (hle : r₀ ≤ r₁) (hstep : (r₁ - r₀) % 4 = 0)
    (hp_lo : r₀ ≤ p) (hp_hi : p ≤ r₁) (hp_mod : (p - r₀) % 4 = 0) :
    (p, n - p) ∈ stepAscDiagList r₀ n ((r₁ - r₀) / 4 + 1) := by
  rw [stepAscDiagList, List.mem_map]
  refine ⟨(p - r₀) / 4, List.mem_range.mpr ?_, ?_⟩
  · have := Nat.div_le_div_right (c := 4) (by omega : p - r₀ ≤ r₁ - r₀); omega
  · congr 1 <;> omega

/-- Congruence-4 membership criterion for `stepDescDiagList`. -/
theorem mem_stepDescDiagList_of_mod {r₁ r₀ n p : ℕ} (hle : r₁ ≤ r₀) (hstep : (r₀ - r₁) % 4 = 0)
    (hp_lo : r₁ ≤ p) (hp_hi : p ≤ r₀) (hp_mod : (r₀ - p) % 4 = 0) :
    (p, n - p) ∈ stepDescDiagList r₀ n ((r₀ - r₁) / 4 + 1) := by
  rw [stepDescDiagList, List.mem_map]
  refine ⟨(r₀ - p) / 4, List.mem_range.mpr ?_, ?_⟩
  · have := Nat.div_le_div_right (c := 4) (by omega : r₀ - p ≤ r₀ - r₁); omega
  · congr 1 <;> omega

/-- Generic strictly descending chain theorem for `stepAscDiagList` on `mixedPosEnergy`. -/
theorem stepAscDiagList_isChain_mixedPos {r₀ n count : ℕ} (hn : 5 < n) (ho : Odd n)
    (hr0_mod : r₀ % 4 = 2) (hr0_ge : 2 ≤ r₀)
    (hbound : 0 < count → 3 * (r₀ + 4 * (count - 1)) ≤ 2 * n) :
    ((stepAscDiagList r₀ n count).map mixedPosEnergy).IsChain (· > ·) := by
  rw [stepAscDiagList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hle : 3 * (r₀ + 4 * (i + 1)) ≤ 2 * n := by have := hbound (by omega); omega
  exact mixedPosEnergy_mod2_strictAntiOn hn ho (a := r₀ + 4 * i) (b := r₀ + 4 * (i + 1))
    ⟨by omega, hr0_ge.trans (Nat.le_add_right _ _), by omega⟩ ⟨by omega, by omega, hle⟩ (by omega)

/-- Generic strictly descending chain theorem for `stepDescDiagList` on `mixedPosEnergy` when
`r₀ % 4 = 2` (`[2n/3, n - 2]`). -/
theorem stepDescDiagList_isChain_mixedPos_mod2 {r₀ n count : ℕ} (hn : 5 < n) (ho : Odd n)
    (hr0_mod : r₀ % 4 = 2) (hr0_hi : r₀ ≤ n - 2)
    (hbound : 0 < count → 2 * n ≤ 3 * (r₀ - 4 * (count - 1))) :
    ((stepDescDiagList r₀ n count).map mixedPosEnergy).IsChain (· > ·) := by
  rw [stepDescDiagList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hlo : 2 * n ≤ 3 * (r₀ - 4 * (i + 1)) := by have := hbound (by omega); omega
  exact mixedPosEnergy_mod2_strictMonoOn hn ho (a := r₀ - 4 * (i + 1)) (b := r₀ - 4 * i)
    ⟨by omega, hlo, by omega⟩ ⟨by omega, by omega, by omega⟩ (by omega)

/-- Generic strictly descending chain theorem for `stepDescDiagList` on `mixedPosEnergy` when
`r₀ % 4 = 0`. -/
theorem stepDescDiagList_isChain_mixedPos_mod0 {r₀ n count : ℕ} (hn : 5 < n) (ho : Odd n)
    (hr0_mod : r₀ % 4 = 0) (hr0_hi : r₀ ≤ n - 2)
    (hbound : 0 < count → 4 ≤ r₀ - 4 * (count - 1)) :
    ((stepDescDiagList r₀ n count).map mixedPosEnergy).IsChain (· > ·) := by
  rw [stepDescDiagList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hlo : 4 ≤ r₀ - 4 * (i + 1) := by have := hbound (by omega); omega
  exact mixedPosEnergy_mod0_strictMonoOn hn ho (a := r₀ - 4 * (i + 1)) (b := r₀ - 4 * i)
    ⟨by omega, hlo, by omega⟩ ⟨by omega, by omega, by omega⟩ (by omega)

/-- Generic strictly descending chain theorem for `stepAscDiagList` on `mixedNegEnergy`. -/
theorem stepAscDiagList_isChain_mixedNeg {r₀ n count : ℕ} (hn : 5 < n) (ho : Odd n)
    (hr0_mod : r₀ % 4 = 0) (hr0_ge : 4 ≤ r₀)
    (hbound : 0 < count → 3 * (r₀ + 4 * (count - 1)) ≤ 2 * n) :
    ((stepAscDiagList r₀ n count).map mixedNegEnergy).IsChain (· > ·) := by
  rw [stepAscDiagList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hle : 3 * (r₀ + 4 * (i + 1)) ≤ 2 * n := by have := hbound (by omega); omega
  exact mixedNegEnergy_mod0_strictAntiOn hn ho (a := r₀ + 4 * i) (b := r₀ + 4 * (i + 1))
    ⟨by omega, hr0_ge.trans (Nat.le_add_right _ _), by omega⟩ ⟨by omega, by omega, hle⟩ (by omega)

/-- Generic strictly descending chain theorem for `stepDescDiagList` on `mixedNegEnergy` when
`r₀ % 4 = 0` (`[2n/3, n - 2]`). -/
theorem stepDescDiagList_isChain_mixedNeg_mod0 {r₀ n count : ℕ} (hn : 5 < n) (ho : Odd n)
    (hr0_mod : r₀ % 4 = 0) (hr0_hi : r₀ ≤ n - 2)
    (hbound : 0 < count → 2 * n ≤ 3 * (r₀ - 4 * (count - 1)) ∧ 4 ≤ r₀ - 4 * (count - 1)) :
    ((stepDescDiagList r₀ n count).map mixedNegEnergy).IsChain (· > ·) := by
  rw [stepDescDiagList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  obtain ⟨hlo1, hlo2⟩ := hbound (by omega)
  have h4 : 4 * (i + 1) ≤ 4 * (count - 1) := by omega
  exact mixedNegEnergy_mod0_strictMonoOn hn ho (a := r₀ - 4 * (i + 1)) (b := r₀ - 4 * i)
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (by omega)

/-- Generic strictly descending chain theorem for `stepDescDiagList` on `mixedNegEnergy` when
`r₀ % 4 = 2`. -/
theorem stepDescDiagList_isChain_mixedNeg_mod2 {r₀ n count : ℕ} (hn : 5 < n) (ho : Odd n)
    (hr0_mod : r₀ % 4 = 2) (hr0_hi : r₀ ≤ n - 2)
    (hbound : 0 < count → 2 ≤ r₀ - 4 * (count - 1)) :
    ((stepDescDiagList r₀ n count).map mixedNegEnergy).IsChain (· > ·) := by
  rw [stepDescDiagList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hlo : 2 ≤ r₀ - 4 * (i + 1) := by have := hbound (by omega); omega
  exact mixedNegEnergy_mod2_strictMonoOn hn ho (a := r₀ - 4 * (i + 1)) (b := r₀ - 4 * i)
    ⟨by omega, hlo, by omega⟩ ⟨by omega, by omega, by omega⟩ (by omega)

/-- Generic strictly descending chain theorem for `stepDownFstList` on `mixedPosEnergy` when
`r₀ % 4 = 2`. -/
theorem stepDownFstList_isChain_mixedPos_mod2 {r₀ q count : ℕ} (hr0_mod : r₀ % 4 = 2)
    (hbound : 0 < count → 2 ≤ r₀ - 4 * (count - 1)) :
    ((stepDownFstList r₀ q count).map mixedPosEnergy).IsChain (· > ·) := by
  rw [stepDownFstList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hlo : 2 ≤ r₀ - 4 * (i + 1) := by have := hbound (by omega); omega
  simpa [mixedPosEnergy_pair] using @posCycleEnergy_even_mod2_strictMono (r₀ - 4 * (i + 1))
    (r₀ - 4 * i) (by omega) (by omega) hlo (by omega)

/-- Generic strictly descending chain theorem for `stepDownFstList` on `mixedPosEnergy` when
`r₀ % 4 = 0`. -/
theorem stepDownFstList_isChain_mixedPos_mod0 {r₀ q count : ℕ} (hr0_mod : r₀ % 4 = 0)
    (hbound : 0 < count → 4 ≤ r₀ - 4 * (count - 1)) :
    ((stepDownFstList r₀ q count).map mixedPosEnergy).IsChain (· > ·) := by
  rw [stepDownFstList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hlo : 4 ≤ r₀ - 4 * (i + 1) := by have := hbound (by omega); omega
  simpa [mixedPosEnergy_pair] using @posCycleEnergy_even_mod0_strictMono (r₀ - 4 * (i + 1))
    (r₀ - 4 * i) (by omega) (by omega) hlo (by omega)

/-- Generic strictly descending chain theorem for `stepDownFstList` on `mixedNegEnergy` when
`r₀ % 4 = 0`. -/
theorem stepDownFstList_isChain_mixedNeg_mod0 {r₀ q count : ℕ} (hr0_mod : r₀ % 4 = 0)
    (hbound : 0 < count → 4 ≤ r₀ - 4 * (count - 1)) :
    ((stepDownFstList r₀ q count).map mixedNegEnergy).IsChain (· > ·) := by
  rw [stepDownFstList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hlo : 4 ≤ r₀ - 4 * (i + 1) := by have := hbound (by omega); omega
  simpa [mixedNegEnergy_pair] using @negCycleEnergy_even_mod0_strictMono (r₀ - 4 * (i + 1))
    (r₀ - 4 * i) (by omega) (by omega) hlo (by omega)

/-- Generic strictly descending chain theorem for `stepDownFstList` on `mixedNegEnergy` when
`r₀ % 4 = 2`. -/
theorem stepDownFstList_isChain_mixedNeg_mod2 {r₀ q count : ℕ} (hr0_mod : r₀ % 4 = 2)
    (hbound : 0 < count → 2 ≤ r₀ - 4 * (count - 1)) :
    ((stepDownFstList r₀ q count).map mixedNegEnergy).IsChain (· > ·) := by
  rw [stepDownFstList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  have hlo : 2 ≤ r₀ - 4 * (i + 1) := by have := hbound (by omega); omega
  simpa [mixedNegEnergy_pair] using @negCycleEnergy_even_mod2_strictMono (r₀ - 4 * (i + 1))
    (r₀ - 4 * i) (by omega) (by omega) hlo (by omega)

/-- Generic strictly descending chain theorem for `stepDownSndList` on `mixedPosEnergy`. -/
theorem stepDownSndList_isChain_mixedPos {p q₀ count : ℕ} (hq0 : Odd q₀)
    (hbound : 0 < count → 1 ≤ q₀ - 2 * (count - 1)) :
    ((stepDownSndList p q₀ count).map mixedPosEnergy).IsChain (· > ·) := by
  rw [stepDownSndList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  obtain ⟨t, rfl⟩ := hq0
  have hlo : 1 ≤ 2 * t + 1 - 2 * (i + 1) := by have := hbound (by omega); omega
  simpa [mixedPosEnergy_pair] using mixed_posCycleEnergy_odd_strictMono
    ⟨t - (i + 1), by omega⟩ ⟨t - i, by omega⟩ hlo (by omega)

/-- Generic strictly descending chain theorem for `stepDownSndList` on `mixedNegEnergy`. -/
theorem stepDownSndList_isChain_mixedNeg {p q₀ count : ℕ} (hq0 : Odd q₀)
    (hbound : 0 < count → 1 ≤ q₀ - 2 * (count - 1)) :
    ((stepDownSndList p q₀ count).map mixedNegEnergy).IsChain (· > ·) := by
  rw [stepDownSndList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  obtain ⟨t, rfl⟩ := hq0
  have hlo : 1 ≤ 2 * t + 1 - 2 * (i + 1) := by have := hbound (by omega); omega
  have ho1 : Odd (2 * t + 1 - 2 * i) := ⟨t - i, by omega⟩
  have ho2 : Odd (2 * t + 1 - 2 * (i + 1)) := ⟨t - (i + 1), by omega⟩
  dsimp only [Function.comp_apply, mixedNegEnergy_pair]
  rw [negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp ho1),
    negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp ho2)]
  linarith [mixed_posCycleEnergy_odd_strictMono ho2 ho1 hlo (by omega)]

/-! #### Complete-Chain Segment Builders -/

/-- Left-then-right tail from `(p, q)` (`p ≡ 2 mod 4`, `Odd q ≥ 3`) to `(2, 3)` for positive
cycles. -/
def mixedPosTailLR (p q : ℕ) : List (ℕ × ℕ) :=
  stepDownFstList (p - 4) q ((p - 2) / 4) ++ stepDownSndList 2 (q - 2) ((q - 3) / 2)

/-- Right-then-left tail from `(p, q)` (`p ≡ 2 mod 4`, `Odd q ≥ 3`) to `(2, 3)` for positive
cycles. -/
def mixedPosTailRL (p q : ℕ) : List (ℕ × ℕ) :=
  stepDownSndList p (q - 2) ((q - 3) / 2) ++ stepDownFstList (p - 4) 3 ((p - 2) / 4)

/-- Complete ascending-diagonal chain for positive cycles (`r ≡ 2 mod 4`, `r ∈ [2, 2n/3]`). -/
def mixedPosChainAscLR (lo hi n : ℕ) : List (ℕ × ℕ) :=
  if lo ≤ hi then stepAscDiagList lo n ((hi - lo) / 4 + 1) ++ mixedPosTailLR hi (n - hi) else []

/-- Complete descending-diagonal left-then-right chain for positive cycles (`r ≡ 2 mod 4`,
`r ∈ [2n/3, n - 2]`). -/
def mixedPosChainDescLR (lo hi n : ℕ) : List (ℕ × ℕ) :=
  if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedPosTailLR lo (n - lo) else []

/-- Complete descending-diagonal right-then-left chain for positive cycles (`r ≡ 2 mod 4`,
`r ∈ [2n/3, n - 2]`). -/
def mixedPosChainDescRL (lo hi n : ℕ) : List (ℕ × ℕ) :=
  if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedPosTailRL lo (n - lo) else []

/-- Positive `r ≡ 0 mod 4` chain down to `(4, 3)` (with optional `[(2, 3)]` appended for the
final equality step). -/
def mixedPosChainMod0 (hi n : ℕ) : List (ℕ × ℕ) :=
  stepDescDiagList hi n ((hi - 4) / 4 + 1) ++ stepDownSndList 4 (n - 6) ((n - 7) / 2)

/-- Right-only tail from `(2, n - 2)` down to `(2, 3)` for negative `r ≡ 2 mod 4` chains. -/
def mixedNegTailR (n : ℕ) : List (ℕ × ℕ) :=
  stepDownSndList 2 (n - 4) ((n - 5) / 2)

/-- Left-then-right tail from `(p, q)` (`p ≡ 0 mod 4`, `Odd q ≥ 3`) to `(2, 3)` for negative
cycles. -/
def mixedNegTailLR (p q : ℕ) : List (ℕ × ℕ) :=
  stepDownFstList (p - 4) q ((p - 4) / 4) ++ stepDownSndList 4 (q - 2) ((q - 3) / 2) ++ [(2, 3)]

/-- Right-then-left tail from `(p, q)` (`p ≡ 0 mod 4`, `Odd q ≥ 3`) to `(2, 3)` for negative
cycles. -/
def mixedNegTailRL (p q : ℕ) : List (ℕ × ℕ) :=
  stepDownSndList p (q - 2) ((q - 3) / 2) ++ stepDownFstList (p - 4) 3 ((p - 4) / 4) ++ [(2, 3)]

/-- Complete ascending-diagonal chain for negative cycles (`r ≡ 0 mod 4`, `r ∈ [2, 2n/3]`). -/
def mixedNegChainAscLR (lo hi n : ℕ) : List (ℕ × ℕ) :=
  if lo ≤ hi then stepAscDiagList lo n ((hi - lo) / 4 + 1) ++ mixedNegTailLR hi (n - hi) else []

/-- Complete descending-diagonal left-then-right chain for negative cycles (`r ≡ 0 mod 4`,
`r ∈ [2n/3, n - 2]`). -/
def mixedNegChainDescLR (lo hi n : ℕ) : List (ℕ × ℕ) :=
  if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedNegTailLR lo (n - lo) else []

/-- Complete descending-diagonal right-then-left chain for negative cycles (`r ≡ 0 mod 4`,
`r ∈ [2n/3, n - 2]`). -/
def mixedNegChainDescRL (lo hi n : ℕ) : List (ℕ × ℕ) :=
  if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedNegTailRL lo (n - lo) else []

/-- Complete descending-diagonal chain for negative cycles (`r ≡ 2 mod 4`). -/
def mixedNegChainMod2 (hi n : ℕ) : List (ℕ × ℕ) :=
  stepDescDiagList hi n ((hi - 2) / 4 + 1) ++ mixedNegTailR n

/-- Definitional unfolding of `stepAscDiagList`. -/
lemma stepAscDiagList_def (r₀ n count : ℕ) :
    stepAscDiagList r₀ n count =
      (List.range count).map fun i ↦ (r₀ + 4 * i, n - (r₀ + 4 * i)) := rfl

/-- Definitional unfolding of `stepDescDiagList`. -/
lemma stepDescDiagList_def (r₀ n count : ℕ) :
    stepDescDiagList r₀ n count =
      (List.range count).map fun i ↦ (r₀ - 4 * i, n - (r₀ - 4 * i)) := rfl

/-- Definitional unfolding of `stepDownFstList`. -/
lemma stepDownFstList_def (r₀ q count : ℕ) :
    stepDownFstList r₀ q count = (List.range count).map fun i ↦ (r₀ - 4 * i, q) := rfl

/-- Definitional unfolding of `stepDownSndList`. -/
lemma stepDownSndList_def (p q₀ count : ℕ) :
    stepDownSndList p q₀ count = (List.range count).map fun i ↦ (p, q₀ - 2 * i) := rfl

/-- Definitional unfolding of `mixedPosTailLR`. -/
lemma mixedPosTailLR_def (p q : ℕ) :
    mixedPosTailLR p q =
      stepDownFstList (p - 4) q ((p - 2) / 4) ++ stepDownSndList 2 (q - 2) ((q - 3) / 2) := rfl

/-- Definitional unfolding of `mixedPosTailRL`. -/
lemma mixedPosTailRL_def (p q : ℕ) :
    mixedPosTailRL p q =
      stepDownSndList p (q - 2) ((q - 3) / 2) ++ stepDownFstList (p - 4) 3 ((p - 2) / 4) := rfl

/-- Definitional unfolding of `mixedPosChainAscLR`. -/
lemma mixedPosChainAscLR_def (lo hi n : ℕ) :
    mixedPosChainAscLR lo hi n =
      if lo ≤ hi then stepAscDiagList lo n ((hi - lo) / 4 + 1) ++ mixedPosTailLR hi (n - hi)
      else [] := rfl

/-- Definitional unfolding of `mixedPosChainDescLR`. -/
lemma mixedPosChainDescLR_def (lo hi n : ℕ) :
    mixedPosChainDescLR lo hi n =
      if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedPosTailLR lo (n - lo)
      else [] := rfl

/-- Definitional unfolding of `mixedPosChainDescRL`. -/
lemma mixedPosChainDescRL_def (lo hi n : ℕ) :
    mixedPosChainDescRL lo hi n =
      if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedPosTailRL lo (n - lo)
      else [] := rfl

/-- Definitional unfolding of `mixedPosChainMod0`. -/
lemma mixedPosChainMod0_def (hi n : ℕ) :
    mixedPosChainMod0 hi n =
      stepDescDiagList hi n ((hi - 4) / 4 + 1) ++ stepDownSndList 4 (n - 6) ((n - 7) / 2) := rfl

/-- Definitional unfolding of `mixedNegTailR`. -/
lemma mixedNegTailR_def (n : ℕ) :
    mixedNegTailR n = stepDownSndList 2 (n - 4) ((n - 5) / 2) := rfl

/-- Definitional unfolding of `mixedNegTailLR`. -/
lemma mixedNegTailLR_def (p q : ℕ) :
    mixedNegTailLR p q =
      stepDownFstList (p - 4) q ((p - 4) / 4) ++ stepDownSndList 4 (q - 2) ((q - 3) / 2) ++
        [(2, 3)] := rfl

/-- Definitional unfolding of `mixedNegTailRL`. -/
lemma mixedNegTailRL_def (p q : ℕ) :
    mixedNegTailRL p q =
      stepDownSndList p (q - 2) ((q - 3) / 2) ++ stepDownFstList (p - 4) 3 ((p - 4) / 4) ++
        [(2, 3)] := rfl

/-- Definitional unfolding of `mixedNegChainAscLR`. -/
lemma mixedNegChainAscLR_def (lo hi n : ℕ) :
    mixedNegChainAscLR lo hi n =
      if lo ≤ hi then stepAscDiagList lo n ((hi - lo) / 4 + 1) ++ mixedNegTailLR hi (n - hi)
      else [] := rfl

/-- Definitional unfolding of `mixedNegChainDescLR`. -/
lemma mixedNegChainDescLR_def (lo hi n : ℕ) :
    mixedNegChainDescLR lo hi n =
      if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedNegTailLR lo (n - lo)
      else [] := rfl

/-- Definitional unfolding of `mixedNegChainDescRL`. -/
lemma mixedNegChainDescRL_def (lo hi n : ℕ) :
    mixedNegChainDescRL lo hi n =
      if lo ≤ hi then stepDescDiagList hi n ((hi - lo) / 4 + 1) ++ mixedNegTailRL lo (n - lo)
      else [] := rfl

/-- Definitional unfolding of `mixedNegChainMod2`. -/
lemma mixedNegChainMod2_def (hi n : ℕ) :
    mixedNegChainMod2 hi n = stepDescDiagList hi n ((hi - 2) / 4 + 1) ++ mixedNegTailR n := rfl

/-- Congruence-4 membership criterion for `stepDownFstList`. -/
theorem mem_stepDownFstList_of_mod {hi lo q x : ℕ} (hle : lo ≤ hi)
    (hs : (hi - lo) % 4 = 0) (hx_lo : lo ≤ x) (hx_hi : x ≤ hi) (hx_mod : (hi - x) % 4 = 0) :
    (x, q) ∈ stepDownFstList hi q ((hi - lo) / 4 + 1) := by
  rw [stepDownFstList, List.mem_map]
  refine ⟨(hi - x) / 4, List.mem_range.mpr ?_, ?_⟩
  · have := Nat.div_le_div_right (c := 4) (by omega : hi - x ≤ hi - lo); omega
  · congr 1; omega

/-- Congruence-2 membership criterion for `stepDownSndList`. -/
theorem mem_stepDownSndList_of_mod {p hi lo y : ℕ} (hle : lo ≤ hi)
    (hs : (hi - lo) % 2 = 0) (hy_lo : lo ≤ y) (hy_hi : y ≤ hi) (hy_mod : (hi - y) % 2 = 0) :
    (p, y) ∈ stepDownSndList p hi ((hi - lo) / 2 + 1) := by
  rw [stepDownSndList, List.mem_map]
  refine ⟨(hi - y) / 2, List.mem_range.mpr ?_, ?_⟩
  · have := Nat.div_le_div_right (c := 2) (by omega : hi - y ≤ hi - lo); omega
  · congr 1; omega

private lemma stepAscDiagList_endpoints (lo hi n : ℕ) (hle : lo ≤ hi) (hs : (hi - lo) % 4 = 0) :
    stepAscDiagList lo n ((hi - lo) / 4 + 1) ≠ [] ∧
      (stepAscDiagList lo n ((hi - lo) / 4 + 1)).head? = some (lo, n - lo) ∧
      (stepAscDiagList lo n ((hi - lo) / 4 + 1)).getLast? = some (hi, n - hi) := by
  refine ⟨fun h ↦ by have := congrArg List.length h; simp [stepAscDiagList] at this,
    stepAscDiagList_head? (by omega), ?_⟩
  rw [stepAscDiagList_getLast? (by omega)]; congr 1; ext <;> omega

private lemma stepDescDiagList_endpoints (lo hi n : ℕ) (hle : lo ≤ hi) (hs : (hi - lo) % 4 = 0) :
    stepDescDiagList hi n ((hi - lo) / 4 + 1) ≠ [] ∧
      (stepDescDiagList hi n ((hi - lo) / 4 + 1)).head? = some (hi, n - hi) ∧
      (stepDescDiagList hi n ((hi - lo) / 4 + 1)).getLast? = some (lo, n - lo) := by
  refine ⟨fun h ↦ by have := congrArg List.length h; simp [stepDescDiagList] at this,
    stepDescDiagList_head? (by omega), ?_⟩
  rw [stepDescDiagList_getLast? (by omega)]; congr 1; ext <;> omega

private lemma fst_lt_mod2 (k q : ℕ) :
    mixedPosEnergy (4 * k + 2, q) < mixedPosEnergy (4 * (k + 1) + 2, q) := by
  simpa [mixedPosEnergy_pair] using @posCycleEnergy_even_mod2_strictMono (4 * k + 2)
    (4 * (k + 1) + 2) (by omega) (by omega) (by omega) (by omega)

private lemma fst_lt_mod0 (k q : ℕ) :
    mixedNegEnergy (4 * k + 4, q) < mixedNegEnergy (4 * (k + 1) + 4, q) := by
  simpa [mixedNegEnergy_pair] using @negCycleEnergy_even_mod0_strictMono (4 * k + 4)
    (4 * (k + 1) + 4) (by omega) (by omega) (by omega) (by omega)

private lemma odd_lt_pos (p t₁ t₂ : ℕ) (h₁ : Odd t₁) (h₂ : Odd t₂) (hge : 1 ≤ t₁) (hlt : t₁ < t₂) :
    mixedPosEnergy (p, t₁) < mixedPosEnergy (p, t₂) := by
  simpa [mixedPosEnergy_pair] using mixed_posCycleEnergy_odd_strictMono h₁ h₂ hge hlt

private lemma odd_lt_neg (p t₁ t₂ : ℕ) (h₁ : Odd t₁) (h₂ : Odd t₂) (hge : 1 ≤ t₁) (hlt : t₁ < t₂) :
    mixedNegEnergy (p, t₁) < mixedNegEnergy (p, t₂) := by
  simp only [mixedNegEnergy_pair]
  rw [negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp h₁),
    negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp h₂)]
  linarith [mixed_posCycleEnergy_odd_strictMono h₁ h₂ hge hlt]

private lemma neg_four_three_gt_two_three : mixedNegEnergy (2, 3) < mixedNegEnergy (4, 3) := by
  simp only [mixedNegEnergy_pair, negCycleEnergy_four, negCycleEnergy_two, negCycleEnergy_three]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

private lemma isChain_gt_pair_append3 (E : ℕ × ℕ → ℝ) {l₁ l₂ l₃ : List (ℕ × ℕ)}
    (h₁ : (l₁.map E).IsChain (· > ·)) (h₂ : (l₂.map E).IsChain (· > ·))
    (h₃ : (l₃.map E).IsChain (· > ·))
    (h₁₂ : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, E b < E a)
    (h₂₃ : ∀ a ∈ l₂.getLast?, ∀ b ∈ l₃.head?, E b < E a)
    (h₁₃ : l₂ = [] → ∀ a ∈ l₁.getLast?, ∀ b ∈ l₃.head?, E b < E a) :
    ((l₁ ++ l₂ ++ l₃).map E).IsChain (· > ·) := by
  refine isChain_gt_pair_append_opt E (isChain_gt_pair_append_opt E h₁ h₂ h₁₂) h₃
    fun a ha b hb ↦ ?_
  by_cases h2e : l₂ = []
  · subst h2e; simp only [List.append_nil] at ha; exact h₁₃ rfl a ha b hb
  · rw [List.getLast?_append_of_ne_nil _ h2e] at ha; exact h₂₃ a ha b hb

private lemma join_tailLR (E : ℕ × ℕ → ℝ) (p₀ : ℕ)
    {d : List (ℕ × ℕ)} {k m : ℕ}
    (hd_last : d.getLast? = some (4 * k + p₀, 2 * (m + 1) + 1))
    (hd : (d.map E).IsChain (· > ·))
    (hfst : ∀ k' q, ((stepDownFstList (4 * k' + p₀ - 4) q k').map E).IsChain (· > ·))
    (hsnd : ∀ p' m', ((stepDownSndList p' (2 * m' + 1) m').map E).IsChain (· > ·))
    (hfst_lt : ∀ k' q, E (4 * k' + p₀, q) < E (4 * (k' + 1) + p₀, q))
    (hsnd_lt : ∀ p' t₁ t₂, Odd t₁ → Odd t₂ → 1 ≤ t₁ → t₁ < t₂ → E (p', t₁) < E (p', t₂)) :
    ((d ++ stepDownFstList (4 * k + p₀ - 4) (2 * (m + 1) + 1) k ++
        stepDownSndList p₀ (2 * m + 1) m).map E).IsChain (· > ·) ∧
      (d ++ stepDownFstList (4 * k + p₀ - 4) (2 * (m + 1) + 1) k ++
        stepDownSndList p₀ (2 * m + 1) m).getLast? = some (p₀, 3) := by
  refine ⟨isChain_gt_pair_append3 E hd (hfst k _) (hsnd p₀ m)
      (fun a ha b hb ↦ ?_) (fun a ha b hb ↦ ?_) (fun h2e a ha b hb ↦ ?_), ?_⟩
  · rcases k with _ | k; · simp at hb
    rw [hd_last] at ha; rw [stepDownFstList_head? (by omega)] at hb
    simp only [Option.mem_some_iff] at ha hb
    rw [← ha, ← hb, show 4 * (k + 1) + p₀ - 4 = 4 * k + p₀ by omega]
    exact hfst_lt k _
  · rcases k with _ | k; · simp at ha
    rcases m with _ | m; · simp at hb
    rw [stepDownFstList_getLast? (by omega)] at ha; rw [stepDownSndList_head? (by omega)] at hb
    simp only [Option.mem_some_iff] at ha hb
    rw [← ha, ← hb, show 4 * (k + 1) + p₀ - 4 - 4 * (k + 1 - 1) = p₀ by omega]
    exact hsnd_lt p₀ (2 * (m + 1) + 1) (2 * (m + 2) + 1) ⟨m + 1, rfl⟩ ⟨m + 2, rfl⟩
      (by omega) (by omega)
  · have hk0 : k = 0 := by by_contra hne; exact stepDownFstList_ne_nil (by omega) h2e
    subst hk0; rcases m with _ | m; · simp at hb
    rw [hd_last] at ha; rw [stepDownSndList_head? (by omega)] at hb
    simp only [Option.mem_some_iff] at ha hb
    rw [← ha, ← hb]
    simpa [Nat.zero_add] using
      hsnd_lt p₀ (2 * (m + 1) + 1) (2 * (m + 2) + 1) ⟨m + 1, rfl⟩ ⟨m + 2, rfl⟩
        (by omega) (by omega)
  · rcases m with _ | m
    · rw [stepDownSndList_zero, List.append_nil]
      rcases k with _ | k
      · simpa using hd_last
      · rw [List.getLast?_append_of_ne_nil _ (stepDownFstList_ne_nil (by omega)),
          stepDownFstList_getLast? (by omega)]
        exact congrArg some (Prod.ext (by omega) rfl)
    · rw [List.getLast?_append_of_ne_nil _ (stepDownSndList_ne_nil (by omega)),
        stepDownSndList_getLast? (by omega)]
      exact congrArg some (Prod.ext rfl (by omega))

private lemma join_tailRL (E : ℕ × ℕ → ℝ) (p₀ : ℕ)
    {d : List (ℕ × ℕ)} {k m : ℕ}
    (hd_last : d.getLast? = some (4 * k + p₀, 2 * (m + 1) + 1))
    (hd : (d.map E).IsChain (· > ·))
    (hfst : ∀ k' q, ((stepDownFstList (4 * k' + p₀ - 4) q k').map E).IsChain (· > ·))
    (hsnd : ∀ p' m', ((stepDownSndList p' (2 * m' + 1) m').map E).IsChain (· > ·))
    (hfst_lt : ∀ k' q, E (4 * k' + p₀, q) < E (4 * (k' + 1) + p₀, q))
    (hsnd_lt : ∀ p' t₁ t₂, Odd t₁ → Odd t₂ → 1 ≤ t₁ → t₁ < t₂ → E (p', t₁) < E (p', t₂)) :
    ((d ++ stepDownSndList (4 * k + p₀) (2 * m + 1) m ++
        stepDownFstList (4 * k + p₀ - 4) 3 k).map E).IsChain (· > ·) ∧
      (d ++ stepDownSndList (4 * k + p₀) (2 * m + 1) m ++
        stepDownFstList (4 * k + p₀ - 4) 3 k).getLast? = some (p₀, 3) := by
  refine ⟨isChain_gt_pair_append3 E hd (hsnd (4 * k + p₀) m) (hfst k 3)
      (fun a ha b hb ↦ ?_) (fun a ha b hb ↦ ?_) (fun h2e a ha b hb ↦ ?_), ?_⟩
  · rcases m with _ | m; · simp at hb
    rw [hd_last] at ha; rw [stepDownSndList_head? (by omega)] at hb
    simp only [Option.mem_some_iff] at ha hb
    rw [← ha, ← hb]
    exact hsnd_lt (4 * k + p₀) (2 * (m + 1) + 1) (2 * (m + 2) + 1) ⟨m + 1, rfl⟩ ⟨m + 2, rfl⟩
      (by omega) (by omega)
  · rcases m with _ | m; · simp at ha
    rcases k with _ | k; · simp at hb
    rw [stepDownSndList_getLast? (by omega)] at ha; rw [stepDownFstList_head? (by omega)] at hb
    simp only [Option.mem_some_iff] at ha hb
    rw [← ha, ← hb, show 2 * (m + 1) + 1 - 2 * (m + 1 - 1) = 3 by omega,
      show 4 * (k + 1) + p₀ - 4 = 4 * k + p₀ by omega]
    exact hfst_lt k 3
  · have hm0 : m = 0 := by by_contra hne; exact stepDownSndList_ne_nil (by omega) h2e
    subst hm0; rcases k with _ | k; · simp at hb
    rw [hd_last] at ha; rw [stepDownFstList_head? (by omega)] at hb
    simp only [Option.mem_some_iff] at ha hb
    rw [← ha, ← hb, show 4 * (k + 1) + p₀ - 4 = 4 * k + p₀ by omega]
    exact hfst_lt k 3
  · rcases k with _ | k
    · rw [stepDownFstList_zero, List.append_nil]
      rcases m with _ | m
      · simpa using hd_last
      · rw [List.getLast?_append_of_ne_nil _ (stepDownSndList_ne_nil (by omega)),
          stepDownSndList_getLast? (by omega)]
        exact congrArg some (Prod.ext (by simp) (by omega))
    · rw [List.getLast?_append_of_ne_nil _ (stepDownFstList_ne_nil (by omega)),
        stepDownFstList_getLast? (by omega)]
      exact congrArg some (Prod.ext (by omega) rfl)

private lemma fst_mod2_ok (k q : ℕ) :
    ((stepDownFstList (4 * k + 2 - 4) q k).map mixedPosEnergy).IsChain (· > ·) := by
  cases k with
  | zero => simp
  | succ k => exact stepDownFstList_isChain_mixedPos_mod2 (by omega) (fun _ ↦ by omega)

private lemma fst_mod0_ok (k q : ℕ) :
    ((stepDownFstList (4 * k + 4 - 4) q k).map mixedNegEnergy).IsChain (· > ·) := by
  cases k with
  | zero => simp
  | succ k => exact stepDownFstList_isChain_mixedNeg_mod0 (by omega) (fun _ ↦ by omega)

private lemma snd_pos_ok (p m : ℕ) :
    ((stepDownSndList p (2 * m + 1) m).map mixedPosEnergy).IsChain (· > ·) := by
  cases m with
  | zero => simp
  | succ m => exact stepDownSndList_isChain_mixedPos ⟨m + 1, rfl⟩ (fun _ ↦ by omega)

private lemma snd_neg_ok (p m : ℕ) :
    ((stepDownSndList p (2 * m + 1) m).map mixedNegEnergy).IsChain (· > ·) := by
  cases m with
  | zero => simp
  | succ m => exact stepDownSndList_isChain_mixedNeg ⟨m + 1, rfl⟩ (fun _ ↦ by omega)

private lemma join_diag_posTailLR {d : List (ℕ × ℕ)} {p q : ℕ}
    (hd_last : d.getLast? = some (p, q)) (hd_chain : (d.map mixedPosEnergy).IsChain (· > ·))
    (hp_mod : p % 4 = 2) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    ((d ++ mixedPosTailLR p q).map mixedPosEnergy).IsChain (· > ·) ∧
      (d ++ mixedPosTailLR p q).getLast? = some (2, 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 2 := ⟨p / 4, by omega⟩
  obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [mixedPosTailLR, show (4 * k + 2 - 2) / 4 = k by omega,
    show (2 * (m + 1) + 1 - 3) / 2 = m by omega, show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega,
    ← List.append_assoc]
  exact join_tailLR mixedPosEnergy 2 hd_last hd_chain fst_mod2_ok snd_pos_ok
    fst_lt_mod2 odd_lt_pos

private lemma join_diag_posTailRL {d : List (ℕ × ℕ)} {p q : ℕ}
    (hd_last : d.getLast? = some (p, q)) (hd_chain : (d.map mixedPosEnergy).IsChain (· > ·))
    (hp_mod : p % 4 = 2) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    ((d ++ mixedPosTailRL p q).map mixedPosEnergy).IsChain (· > ·) ∧
      (d ++ mixedPosTailRL p q).getLast? = some (2, 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 2 := ⟨p / 4, by omega⟩
  obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [mixedPosTailRL, show (4 * k + 2 - 2) / 4 = k by omega,
    show (2 * (m + 1) + 1 - 3) / 2 = m by omega, show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega,
    ← List.append_assoc]
  exact join_tailRL mixedPosEnergy 2 hd_last hd_chain fst_mod2_ok snd_pos_ok
    fst_lt_mod2 odd_lt_pos

private lemma append_neg_two_three {l : List (ℕ × ℕ)}
    (hl : (l.map mixedNegEnergy).IsChain (· > ·) ∧ l.getLast? = some (4, 3)) :
    ((l ++ [(2, 3)]).map mixedNegEnergy).IsChain (· > ·) ∧
      (l ++ [(2, 3)]).getLast? = some (2, 3) := by
  refine ⟨isChain_gt_pair_append_opt mixedNegEnergy hl.1 (List.IsChain.singleton _)
      fun a ha b hb ↦ ?_,
    by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩
  rw [hl.2] at ha; simp only [List.head?_cons, Option.mem_some_iff] at ha hb
  rw [← ha, ← hb]; exact neg_four_three_gt_two_three

private lemma join_diag_negTailLR {d : List (ℕ × ℕ)} {p q : ℕ}
    (hd_last : d.getLast? = some (p, q)) (hd_chain : (d.map mixedNegEnergy).IsChain (· > ·))
    (hp_mod : p % 4 = 0) (hp4 : 4 ≤ p) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    ((d ++ mixedNegTailLR p q).map mixedNegEnergy).IsChain (· > ·) ∧
      (d ++ mixedNegTailLR p q).getLast? = some (2, 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 4 := ⟨p / 4 - 1, by omega⟩
  obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [mixedNegTailLR, show (4 * k + 4 - 4) / 4 = k by omega,
    show (2 * (m + 1) + 1 - 3) / 2 = m by omega, show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega,
    ← List.append_assoc, ← List.append_assoc]
  exact append_neg_two_three (join_tailLR mixedNegEnergy 4 hd_last hd_chain
    fst_mod0_ok snd_neg_ok fst_lt_mod0 odd_lt_neg)

private lemma join_diag_negTailRL {d : List (ℕ × ℕ)} {p q : ℕ}
    (hd_last : d.getLast? = some (p, q)) (hd_chain : (d.map mixedNegEnergy).IsChain (· > ·))
    (hp_mod : p % 4 = 0) (hp4 : 4 ≤ p) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    ((d ++ mixedNegTailRL p q).map mixedNegEnergy).IsChain (· > ·) ∧
      (d ++ mixedNegTailRL p q).getLast? = some (2, 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 4 := ⟨p / 4 - 1, by omega⟩
  obtain ⟨t, rfl⟩ := hq_odd; obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [mixedNegTailRL, show (4 * k + 4 - 4) / 4 = k by omega,
    show (2 * (m + 1) + 1 - 3) / 2 = m by omega, show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega,
    ← List.append_assoc, ← List.append_assoc]
  exact append_neg_two_three (join_tailRL mixedNegEnergy 4 hd_last hd_chain
    fst_mod0_ok snd_neg_ok fst_lt_mod0 odd_lt_neg)

/-- Strict ordering and endpoint specification for `mixedPosChainAscLR`. -/
theorem mixedPosChainAscLR_prop {lo hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hlo : lo % 4 = 2) (hlo2 : 2 ≤ lo) (hle : lo ≤ hi) (hstep : (hi - lo) % 4 = 0)
    (hhi : 3 * hi ≤ 2 * n) :
    ((mixedPosChainAscLR lo hi n).map mixedPosEnergy).IsChain (· > ·) ∧
      (mixedPosChainAscLR lo hi n).head? = some (lo, n - lo) ∧
      (mixedPosChainAscLR lo hi n).getLast? = some (2, 3) := by
  obtain ⟨hd_ne, hd_head, hd_last⟩ := stepAscDiagList_endpoints lo hi n hle hstep
  have hd := stepAscDiagList_isChain_mixedPos (r₀ := lo) (n := n) (count := (hi - lo) / 4 + 1)
    hn ho hlo hlo2 (fun _ ↦ by omega)
  obtain ⟨hc, hl⟩ := join_diag_posTailLR hd_last hd (by omega)
    (odd_sub_even ho (by omega) (by omega)) (three_le_odd_sub ho (by omega) (by omega) (by omega))
  simp only [mixedPosChainAscLR, hle, ↓reduceIte]
  exact ⟨hc, by rw [List.head?_append_of_ne_nil _ hd_ne, hd_head], hl⟩

/-- Strict ordering and conditional endpoint specification for `mixedPosChainDescLR`. -/
theorem mixedPosChainDescLR_prop {lo hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_bound : 2 * n ≤ 3 * lo) :
    ((mixedPosChainDescLR lo hi n).map mixedPosEnergy).IsChain (· > ·) ∧
      (lo ≤ hi → (mixedPosChainDescLR lo hi n).head? = some (hi, n - hi) ∧
        (mixedPosChainDescLR lo hi n).getLast? = some (2, 3)) := by
  by_cases hle : lo ≤ hi
  · obtain ⟨hd_ne, hd_head, hd_last⟩ := stepDescDiagList_endpoints lo hi n hle hstep
    have hd := stepDescDiagList_isChain_mixedPos_mod2 (r₀ := hi) (n := n)
      (count := (hi - lo) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ by omega)
    obtain ⟨hc, hl⟩ := join_diag_posTailLR hd_last hd (by omega)
      (odd_sub_even ho (by omega) (by omega)) (three_le_odd_sub ho (by omega) (by omega) (by omega))
    simp only [mixedPosChainDescLR, hle, ↓reduceIte]
    exact ⟨hc, fun _ ↦ ⟨by rw [List.head?_append_of_ne_nil _ hd_ne, hd_head], hl⟩⟩
  · simp [mixedPosChainDescLR, hle]

/-- Strict ordering and conditional endpoint specification for `mixedPosChainDescRL`. -/
theorem mixedPosChainDescRL_prop {lo hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_bound : 2 * n ≤ 3 * lo) :
    ((mixedPosChainDescRL lo hi n).map mixedPosEnergy).IsChain (· > ·) ∧
      (lo ≤ hi → (mixedPosChainDescRL lo hi n).head? = some (hi, n - hi) ∧
        (mixedPosChainDescRL lo hi n).getLast? = some (2, 3)) := by
  by_cases hle : lo ≤ hi
  · obtain ⟨hd_ne, hd_head, hd_last⟩ := stepDescDiagList_endpoints lo hi n hle hstep
    have hd := stepDescDiagList_isChain_mixedPos_mod2 (r₀ := hi) (n := n)
      (count := (hi - lo) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ by omega)
    obtain ⟨hc, hl⟩ := join_diag_posTailRL hd_last hd (by omega)
      (odd_sub_even ho (by omega) (by omega)) (three_le_odd_sub ho (by omega) (by omega) (by omega))
    simp only [mixedPosChainDescRL, hle, ↓reduceIte]
    exact ⟨hc, fun _ ↦ ⟨by rw [List.head?_append_of_ne_nil _ hd_ne, hd_head], hl⟩⟩
  · simp [mixedPosChainDescRL, hle]

/-- Strict ordering through `(4, 3)`, weak `≥` extension with `(2, 3)`, and endpoints for
`mixedPosChainMod0`. -/
theorem mixedPosChainMod0_prop {hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 0) (hhi_ge : 4 ≤ hi) (hhi_le : hi ≤ n - 2) :
    ((mixedPosChainMod0 hi n).map mixedPosEnergy).IsChain (· > ·) ∧
      ((mixedPosChainMod0 hi n ++ [(2, 3)]).map mixedPosEnergy).IsChain (· ≥ ·) ∧
      (mixedPosChainMod0 hi n).head? = some (hi, n - hi) ∧
      (mixedPosChainMod0 hi n).getLast? = some (4, 3) := by
  obtain ⟨a, rfl⟩ := ho; obtain ⟨m, rfl⟩ : ∃ m, a = m + 3 := ⟨a - 3, by omega⟩
  obtain ⟨hd_ne, hd_head, hd_last⟩ := stepDescDiagList_endpoints 4 hi (2 * (m + 3) + 1)
    hhi_ge (by omega)
  have hd := stepDescDiagList_isChain_mixedPos_mod0 (r₀ := hi) (n := 2 * (m + 3) + 1)
    (count := (hi - 4) / 4 + 1) hn ⟨m + 3, rfl⟩ hhi_mod hhi_le (fun _ ↦ by omega)
  have hodd6 : Odd (2 * (m + 3) + 1 - 6) := ⟨m, by omega⟩
  have hr := stepDownSndList_isChain_mixedPos (p := 4) (q₀ := 2 * (m + 3) + 1 - 6)
    (count := (2 * (m + 3) + 1 - 7) / 2) hodd6 (fun _ ↦ by omega)
  have hfull : ((mixedPosChainMod0 hi (2 * (m + 3) + 1)).map mixedPosEnergy).IsChain (· > ·) := by
    refine isChain_gt_pair_append_opt mixedPosEnergy hd hr fun x hx y hy ↦ ?_
    cases m with
    | zero => simp at hy
    | succ m =>
      rw [hd_last] at hx; rw [stepDownSndList_head? (by omega)] at hy
      simp only [Option.mem_some_iff] at hx hy; rw [← hx, ← hy]
      exact odd_lt_pos 4 _ _ hodd6 ⟨m + 2, by omega⟩ (by omega) (by omega)
  have hlast : (mixedPosChainMod0 hi (2 * (m + 3) + 1)).getLast? = some (4, 3) := by
    cases m with
    | zero => simpa [mixedPosChainMod0, show (2 * (0 + 3) + 1 - 7) / 2 = 0 by decide] using hd_last
    | succ m =>
      rw [mixedPosChainMod0, List.getLast?_append_of_ne_nil _ (stepDownSndList_ne_nil (by omega)),
        stepDownSndList_getLast? (by omega)]
      exact congrArg some (Prod.ext rfl (by omega))
  have hge : ((mixedPosChainMod0 hi (2 * (m + 3) + 1) ++ [(2, 3)]).map
      mixedPosEnergy).IsChain (· ≥ ·) := by
    rw [List.map_append]
    refine isChain_ge_append (isChain_gt_to_ge hfull) (List.IsChain.singleton _) fun x hx y hy ↦ ?_
    rw [map_getLast?, hlast] at hx
    simp only [Option.map_some, Option.mem_some_iff, List.map_cons, List.map_nil,
      List.head?_cons] at hx hy
    rw [← hx, ← hy]; exact mixed_pos_four_three_eq_two_three.1.ge
  exact ⟨hfull, hge, by rw [mixedPosChainMod0, List.head?_append_of_ne_nil _ hd_ne, hd_head], hlast⟩

/-- Strict ordering and endpoint specification for `mixedNegChainAscLR`. -/
theorem mixedNegChainAscLR_prop {lo hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hlo : lo % 4 = 0) (hlo4 : 4 ≤ lo) (hle : lo ≤ hi) (hstep : (hi - lo) % 4 = 0)
    (hhi : 3 * hi ≤ 2 * n) :
    ((mixedNegChainAscLR lo hi n).map mixedNegEnergy).IsChain (· > ·) ∧
      (mixedNegChainAscLR lo hi n).head? = some (lo, n - lo) ∧
      (mixedNegChainAscLR lo hi n).getLast? = some (2, 3) := by
  obtain ⟨hd_ne, hd_head, hd_last⟩ := stepAscDiagList_endpoints lo hi n hle hstep
  have hd := stepAscDiagList_isChain_mixedNeg (r₀ := lo) (n := n) (count := (hi - lo) / 4 + 1)
    hn ho hlo hlo4 (fun _ ↦ by omega)
  obtain ⟨hc, hl⟩ := join_diag_negTailLR hd_last hd (by omega) (by omega)
    (odd_sub_even ho (by omega) (by omega)) (three_le_odd_sub ho (by omega) (by omega) (by omega))
  simp only [mixedNegChainAscLR, hle, ↓reduceIte]
  exact ⟨hc, by rw [List.head?_append_of_ne_nil _ hd_ne, hd_head], hl⟩

/-- Strict ordering and conditional endpoint specification for `mixedNegChainDescLR`. -/
theorem mixedNegChainDescLR_prop {lo hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 0) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_ge : 4 ≤ lo) (hlo_bound : 2 * n ≤ 3 * lo) :
    ((mixedNegChainDescLR lo hi n).map mixedNegEnergy).IsChain (· > ·) ∧
      (lo ≤ hi → (mixedNegChainDescLR lo hi n).head? = some (hi, n - hi) ∧
        (mixedNegChainDescLR lo hi n).getLast? = some (2, 3)) := by
  by_cases hle : lo ≤ hi
  · obtain ⟨hd_ne, hd_head, hd_last⟩ := stepDescDiagList_endpoints lo hi n hle hstep
    have hd := stepDescDiagList_isChain_mixedNeg_mod0 (r₀ := hi) (n := n)
      (count := (hi - lo) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ ⟨by omega, by omega⟩)
    obtain ⟨hc, hl⟩ := join_diag_negTailLR hd_last hd (by omega) (by omega)
      (odd_sub_even ho (by omega) (by omega)) (three_le_odd_sub ho (by omega) (by omega) (by omega))
    simp only [mixedNegChainDescLR, hle, ↓reduceIte]
    exact ⟨hc, fun _ ↦ ⟨by rw [List.head?_append_of_ne_nil _ hd_ne, hd_head], hl⟩⟩
  · simp [mixedNegChainDescLR, hle]

/-- Strict ordering and conditional endpoint specification for `mixedNegChainDescRL`. -/
theorem mixedNegChainDescRL_prop {lo hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 0) (hhi_le : hi ≤ n - 2) (hstep : (hi - lo) % 4 = 0)
    (hlo_ge : 4 ≤ lo) (hlo_bound : 2 * n ≤ 3 * lo) :
    ((mixedNegChainDescRL lo hi n).map mixedNegEnergy).IsChain (· > ·) ∧
      (lo ≤ hi → (mixedNegChainDescRL lo hi n).head? = some (hi, n - hi) ∧
        (mixedNegChainDescRL lo hi n).getLast? = some (2, 3)) := by
  by_cases hle : lo ≤ hi
  · obtain ⟨hd_ne, hd_head, hd_last⟩ := stepDescDiagList_endpoints lo hi n hle hstep
    have hd := stepDescDiagList_isChain_mixedNeg_mod0 (r₀ := hi) (n := n)
      (count := (hi - lo) / 4 + 1) hn ho hhi_mod hhi_le (fun _ ↦ ⟨by omega, by omega⟩)
    obtain ⟨hc, hl⟩ := join_diag_negTailRL hd_last hd (by omega) (by omega)
      (odd_sub_even ho (by omega) (by omega)) (three_le_odd_sub ho (by omega) (by omega) (by omega))
    simp only [mixedNegChainDescRL, hle, ↓reduceIte]
    exact ⟨hc, fun _ ↦ ⟨by rw [List.head?_append_of_ne_nil _ hd_ne, hd_head], hl⟩⟩
  · simp [mixedNegChainDescRL, hle]

/-- Strict ordering and endpoint specification for `mixedNegChainMod2`. -/
theorem mixedNegChainMod2_prop {hi n : ℕ} (hn : 5 < n) (ho : Odd n)
    (hhi_mod : hi % 4 = 2) (hhi_le : hi ≤ n - 2) :
    ((mixedNegChainMod2 hi n).map mixedNegEnergy).IsChain (· > ·) ∧
      (mixedNegChainMod2 hi n).head? = some (hi, n - hi) ∧
      (mixedNegChainMod2 hi n).getLast? = some (2, 3) := by
  obtain ⟨a, rfl⟩ := ho; obtain ⟨m, rfl⟩ : ∃ m, a = m + 3 := ⟨a - 3, by omega⟩
  obtain ⟨hd_ne, hd_head, hd_last⟩ := stepDescDiagList_endpoints 2 hi (2 * (m + 3) + 1)
    (by omega) (by omega)
  have hd := stepDescDiagList_isChain_mixedNeg_mod2 (r₀ := hi) (n := 2 * (m + 3) + 1)
    (count := (hi - 2) / 4 + 1) hn ⟨m + 3, rfl⟩ hhi_mod hhi_le (fun _ ↦ by omega)
  have hodd4 : Odd (2 * (m + 3) + 1 - 4) := ⟨m + 1, by omega⟩
  have hr := stepDownSndList_isChain_mixedNeg (p := 2) (q₀ := 2 * (m + 3) + 1 - 4)
    (count := (2 * (m + 3) + 1 - 5) / 2) hodd4 (fun _ ↦ by omega)
  have hfull : ((mixedNegChainMod2 hi (2 * (m + 3) + 1)).map mixedNegEnergy).IsChain (· > ·) := by
    refine isChain_gt_pair_append_opt mixedNegEnergy hd hr fun x hx y hy ↦ ?_
    rw [hd_last] at hx; rw [mixedNegTailR, stepDownSndList_head? (by omega)] at hy
    simp only [Option.mem_some_iff] at hx hy; rw [← hx, ← hy]
    exact odd_lt_neg 2 _ _ hodd4 ⟨m + 2, by omega⟩ (by omega) (by omega)
  have hlast : (mixedNegChainMod2 hi (2 * (m + 3) + 1)).getLast? = some (2, 3) := by
    rw [mixedNegChainMod2, mixedNegTailR,
      List.getLast?_append_of_ne_nil _ (stepDownSndList_ne_nil (by omega)),
      stepDownSndList_getLast? (by omega)]
    exact congrArg some (Prod.ext rfl (by omega))
  exact ⟨hfull, by rw [mixedNegChainMod2, List.head?_append_of_ne_nil _ hd_ne, hd_head], hlast⟩

end ChainBuilders

/-! ### Theorem 3.27: Extremal Mixed-Cycle Energy -/

section ExtremalBounds

private lemma pi_lt_32 : Real.pi < (3.2 : ℝ) := by
  have hz : Real.pi / 4 ∈ Set.Ioc 0 (Real.pi / 2) :=
    ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩
  have hcot := (lem7 hz).2
  have h1 : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self]
    positivity
  rw [h1, one_div_div] at hcot
  have hle : 1 ≤ (48 - Real.pi ^ 2) / (12 * Real.pi) := by
    have : 4 / Real.pi - Real.pi / 4 / 3 = (48 - Real.pi ^ 2) / (12 * Real.pi) := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hmul : 12 * Real.pi ≤ 48 - Real.pi ^ 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 12 * Real.pi)).mp hle]
  by_contra h; push Not at h
  have : (3.2 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  linarith

private lemma diag_end_le_two {n : ℕ} (hn : 5 ≤ n) (hn_odd : Odd n) :
    2 / Real.sin (Real.pi / (n - 3 : ℕ)) +
        1 / Real.sin (Real.pi / (2 * ((n : ℝ) - (n - 3 : ℕ)))) ≤
      posCycleEnergy 2 + posCycleEnergy (n - 2) := by
  have hnr_odd : (n - 2) % 2 = 1 := by obtain ⟨a, ha⟩ := hn_odd; omega
  rw [posCycleEnergy_two, posCycleEnergy_eq_csc_of_odd hnr_odd]
  rcases show n = 5 ∨ n = 7 ∨ 9 ≤ n by obtain ⟨a, ha⟩ := hn_odd; omega with rfl | rfl | hn9
  · rw [show (5 - 3 : ℕ) = 2 by decide, show (5 - 2 : ℕ) = 3 by decide]
    norm_num [show Real.pi / (2 * ((5 : ℝ) - (2 : ℕ))) = Real.pi / 6 by norm_num,
      show Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 by norm_num, Real.sin_pi_div_six]
  · have hpi10 : Real.pi / 10 ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩
    have hsin10_pos : 0 < Real.sin (Real.pi / 10) :=
      Real.sin_pos_of_pos_of_lt_pi hpi10.1 (hpi10.2.trans (half_lt_self Real.pi_pos))
    have h10_le : 10 / Real.pi ≤ 1 / Real.sin (Real.pi / 10) := by
      calc 10 / Real.pi = 1 / (Real.pi / 10) := by rw [one_div_div]
        _ ≤ 1 / Real.sin (Real.pi / 10) :=
          one_div_le_one_div_of_le hsin10_pos (sin_bounds_Ioo hpi10).2
    rw [show (7 - 3 : ℕ) = 4 by decide, show (7 - 2 : ℕ) = 5 by decide,
      show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by norm_num,
      show Real.pi / (2 * (((7 : ℕ) : ℝ) - ((4 : ℕ) : ℝ))) = Real.pi / 6 by norm_num,
      show Real.pi / (2 * ((5 : ℕ) : ℝ)) = Real.pi / 10 by norm_num,
      Real.sin_pi_div_four, Real.sin_pi_div_six]
    have hsqrt_lt : √2 < 1.415 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have h10_gt : 10 / (3.2 : ℝ) < 10 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos pi_lt_32
    have h2sq : 2 / (√2 / 2) = 2 * √2 := by
      calc 2 / (√2 / 2) = 2 * ((√2) ^ 2 / √2) := by rw [Real.sq_sqrt (by norm_num)]; ring
        _ = 2 * √2 := by field_simp [(by positivity : √2 ≠ 0)]
    linarith
  · set z : ℝ := ((n - 3 : ℕ) : ℝ)
    have hz6 : 6 ≤ z := by
      change (6 : ℝ) ≤ ((n - 3 : ℕ) : ℝ); exact_mod_cast (by omega : 6 ≤ n - 3)
    have hz_eq : (n : ℝ) - z = 3 := by simp only [z, Nat.cast_sub (by omega : 3 ≤ n)]; ring
    have hn2_eq : ((n - 2 : ℕ) : ℝ) = z + 1 := by
      simp only [z, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; ring
    rw [hz_eq, hn2_eq, show Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 by ring,
      Real.sin_pi_div_six, show 1 / (1 / 2 : ℝ) = 2 by norm_num]
    have hpi_lt : Real.pi < 3.2 := pi_lt_32
    have hx_mem : Real.pi / z ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨div_pos Real.pi_pos (by linarith),
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)⟩
    have hx_lt_one : Real.pi / z < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hsq_lt : (Real.pi / z) ^ 2 < 1 := by
      have hp := pow_lt_pow_left₀ hx_lt_one hx_mem.1.le two_ne_zero; linarith
    have hsub_pos : 0 < Real.pi / z - (Real.pi / z) ^ 3 / 6 := by have := hx_mem.1; nlinarith
    have hinv_le := one_div_le_one_div_of_le hsub_pos (sin_bounds_Ioo hx_mem).1
    have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
    have hden_pos : 0 < 6 * z ^ 2 - Real.pi ^ 2 := by
      have : (6 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz6 2; nlinarith
    have hrew : 1 / (Real.pi / z - (Real.pi / z) ^ 3 / 6) =
        z / Real.pi + Real.pi * z / (6 * z ^ 2 - Real.pi ^ 2) := by
      have hz_ne : z ≠ 0 := by linarith
      have hden_eq : Real.pi / z - (Real.pi / z) ^ 3 / 6 =
          Real.pi * (6 * z ^ 2 - Real.pi ^ 2) / (6 * z ^ 3) := by field_simp [hz_ne]
      rw [hden_eq, one_div_div]; field_simp [Real.pi_ne_zero, hden_pos.ne', hz_ne]; ring
    have hrat : Real.pi * z / (6 * z ^ 2 - Real.pi ^ 2) ≤
        Real.pi * 6 / (6 * (6 : ℝ) ^ 2 - Real.pi ^ 2) :=
      inequality_repaired hz6 (by norm_num) (by norm_num) (by nlinarith)
    have hrat_lt : Real.pi * 6 / (6 * (6 : ℝ) ^ 2 - Real.pi ^ 2) < 1 / Real.pi := by
      rw [div_lt_div_iff₀ (by linarith : 0 < 6 * (6 : ℝ) ^ 2 - Real.pi ^ 2) Real.pi_pos]; nlinarith
    have hy_mem : Real.pi / (2 * (z + 1)) ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨div_pos Real.pi_pos (by linarith),
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)⟩
    have hcsc_lb : (2 * (z + 1)) / Real.pi ≤ 1 / Real.sin (Real.pi / (2 * (z + 1))) := by
      have hspos :=
        Real.sin_pos_of_pos_of_lt_pi hy_mem.1 (hy_mem.2.trans (half_lt_self Real.pi_pos))
      calc (2 * (z + 1)) / Real.pi = 1 / (Real.pi / (2 * (z + 1))) := by rw [one_div_div]
        _ ≤ 1 / Real.sin (Real.pi / (2 * (z + 1))) :=
          one_div_le_one_div_of_le hspos (sin_bounds_Ioo hy_mem).2
    linarith [show (2 * (z + 1)) / Real.pi = 2 * (z / Real.pi) + 2 * (1 / Real.pi) by ring,
      show 2 / Real.sin (Real.pi / z) = 2 * (1 / Real.sin (Real.pi / z)) by ring]

/-- Maximal mixed-cycle pair energy: for every odd `n ≥ 5`, even `p ≥ 2`, odd `q ≥ 3` with
`p + q ≤ n`, and arbitrary signs `σ₁, σ₂ : ℤˣ`,
`cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤ posCycleEnergy 2 + posCycleEnergy (n - 2)`. -/
theorem mixed_extremal_max_le {n p q : ℕ} (hn : 5 ≤ n) (hn_odd : Odd n) (hp_even : Even p)
    (hp2 : 2 ≤ p) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤ posCycleEnergy 2 + posCycleEnergy (n - 2) := by
  have hnp_odd : Odd (n - p) := by
    obtain ⟨a, ha⟩ := hn_odd; obtain ⟨b, rfl⟩ := hp_even; exact ⟨a - b, by omega⟩
  have hq_le := mixed_posCycleEnergy_odd_mono hq_odd hnp_odd (by omega) (by omega)
  have hsum_le : cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤
      2 / Real.sin (Real.pi / p) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - p))) := by
    have hp_le := cycleEnergy_even_le_csc hp2 hp_even σ₁
    have hq_eq : cycleEnergy q σ₂ = posCycleEnergy q := by
      rcases Int.units_eq_one_or σ₂ with rfl | rfl
      · exact cycleEnergy_one q
      · exact negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp hq_odd)
    have hnp_csc : posCycleEnergy (n - p) = 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - p))) := by
      rw [posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp hnp_odd), Nat.cast_sub (by omega)]
    linarith
  rcases show n = 5 ∨ 7 ≤ n by obtain ⟨a, ha⟩ := hn_odd; omega with rfl | hn7
  · have hp_eq : p = 2 := by obtain ⟨b, rfl⟩ := hp_even; omega
    subst hp_eq
    rw [posCycleEnergy_two, posCycleEnergy_eq_csc_of_odd (by decide : (5 - 2) % 2 = 1)]
    rwa [show 2 / Real.sin (Real.pi / (2 : ℕ)) = 2 by simp, ← Nat.cast_sub (by omega : 2 ≤ 5)]
      at hsum_le
  · have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
    by_cases hmid : 3 * p ≤ 2 * n
    · have hf_le : 2 / Real.sin (Real.pi / p) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - p))) ≤
          posCycleEnergy 2 + posCycleEnergy (n - 2) := by
        have hnr2_odd : (n - 2) % 2 = 1 := by obtain ⟨a, ha⟩ := hn_odd; omega
        rw [show posCycleEnergy 2 + posCycleEnergy (n - 2) =
            2 / Real.sin (Real.pi / 2) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - 2))) by
          simp [posCycleEnergy_two, posCycleEnergy_eq_csc_of_odd hnr2_odd,
            Nat.cast_sub (by omega : 2 ≤ n)]]
        rcases eq_or_lt_of_le hp2 with rfl | hp_gt
        · simp
        · exact ((lemn2_part2_of_six_le hn6).1 ⟨le_rfl, by linarith⟩
            ⟨by exact_mod_cast hp2, by linarith [show (3 * p : ℝ) ≤ 2 * n by exact_mod_cast hmid]⟩
            (by exact_mod_cast hp_gt)).le
      exact hsum_le.trans hf_le
    · have hp_le_n3 : p ≤ n - 3 := by omega
      have hf_le_end :
          2 / Real.sin (Real.pi / p) + 1 / Real.sin (Real.pi / (2 * ((n : ℝ) - p))) ≤
            2 / Real.sin (Real.pi / (n - 3 : ℕ)) +
              1 / Real.sin (Real.pi / (2 * ((n : ℝ) - (n - 3 : ℕ)))) := by
        rcases eq_or_lt_of_le hp_le_n3 with rfl | hp_lt
        · rfl
        · exact (nat_csc_mix_mono (by omega) (by omega) (by omega) hp_lt).le
      exact hsum_le.trans (hf_le_end.trans (diag_end_le_two hn hn_odd))

/-- Minimal mixed-cycle pair energy: for all even `p ≥ 2`, odd `q ≥ 3`, and arbitrary signs
`σ₁, σ₂ : ℤˣ`, `negCycleEnergy 2 + posCycleEnergy 3 ≤ cycleEnergy p σ₁ + cycleEnergy q σ₂`, with
equality iff `p = 2 ∧ σ₁ = -1 ∧ q = 3`. -/
theorem mixed_extremal_min_le {p q : ℕ} (hp_even : Even p) (hp2 : 2 ≤ p)
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (σ₁ σ₂ : ℤˣ) :
    negCycleEnergy 2 + posCycleEnergy 3 ≤ cycleEnergy p σ₁ + cycleEnergy q σ₂ ∧
      (negCycleEnergy 2 + posCycleEnergy 3 = cycleEnergy p σ₁ + cycleEnergy q σ₂ ↔
        p = 2 ∧ σ₁ = -1 ∧ q = 3) := by
  have h3_odd : Odd 3 := by decide
  have hq_ge : posCycleEnergy 3 ≤ cycleEnergy q σ₂ := by
    have heq : cycleEnergy q σ₂ = posCycleEnergy q := by
      rcases Int.units_eq_one_or σ₂ with rfl | rfl
      · exact cycleEnergy_one q
      · exact negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp hq_odd)
    rw [heq]; exact mixed_posCycleEnergy_odd_mono h3_odd hq_odd (by decide) hq3
  have hp_nn : 0 ≤ cycleEnergy p σ₁ := cycleEnergy_nonneg hp2 σ₁
  refine ⟨by rw [negCycleEnergy_two, zero_add]; linarith, ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩⟩
  · have hσ1 : σ₁ = -1 := by
      by_contra hne
      have h1 := (Int.units_eq_one_or σ₁).resolve_right hne; subst h1
      have h2 := posCycleEnergy_even_ge_two hp2 hp_even
      rw [posCycleEnergy_three] at hq_ge
      rw [cycleEnergy_one, negCycleEnergy_two, posCycleEnergy_three, zero_add] at heq; linarith
    subst hσ1
    have hp_eq : p = 2 := by
      by_contra hne
      have hp4 : 4 ≤ p := by obtain ⟨k, rfl⟩ := hp_even; omega
      have hpos := negCycleEnergy_even_pos hp4 hp_even
      rw [posCycleEnergy_three] at hq_ge
      rw [cycleEnergy_neg_one, negCycleEnergy_two, posCycleEnergy_three, zero_add] at heq; linarith
    subst hp_eq
    have hq_eq : q = 3 := by
      by_contra hne
      have hlt := mixed_posCycleEnergy_odd_strictMono h3_odd hq_odd (by decide) (by omega : 3 < q)
      have hqe : cycleEnergy q σ₂ = posCycleEnergy q := by
        rcases Int.units_eq_one_or σ₂ with rfl | rfl
        · exact cycleEnergy_one q
        · exact negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp hq_odd)
      rw [cycleEnergy_neg_one, hqe, negCycleEnergy_two, zero_add] at heq; linarith
    exact ⟨rfl, rfl, hq_eq⟩
  · subst h1 h2 h3
    have hq_eq' : cycleEnergy 3 σ₂ = posCycleEnergy 3 := by
      rcases Int.units_eq_one_or σ₂ with rfl | rfl <;> simp
    rw [cycleEnergy_neg_one, hq_eq']

/-- Combined extremal bounds for mixed even-odd cycle pairs (`5 ≤ n`, `Odd n`, `Even p`, `2 ≤ p`,
`Odd q`, `3 ≤ q`, `p + q ≤ n`). -/
theorem mixed_extremal_le {n p q : ℕ} (hn : 5 ≤ n) (hn_odd : Odd n) (hp_even : Even p)
    (hp2 : 2 ≤ p) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    (cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤ posCycleEnergy 2 + posCycleEnergy (n - 2)) ∧
      (negCycleEnergy 2 + posCycleEnergy 3 ≤ cycleEnergy p σ₁ + cycleEnergy q σ₂ ∧
        (negCycleEnergy 2 + posCycleEnergy 3 = cycleEnergy p σ₁ + cycleEnergy q σ₂ ↔
          p = 2 ∧ σ₁ = -1 ∧ q = 3)) :=
  ⟨mixed_extremal_max_le hn hn_odd hp_even hp2 hq_odd hq3 hpq σ₁ σ₂,
    mixed_extremal_min_le hp_even hp2 hq_odd hq3 σ₁ σ₂⟩

end ExtremalBounds

end Papers.arxiv_2004_04032
