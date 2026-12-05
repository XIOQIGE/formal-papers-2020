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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.List.Chain
import Papers.arxiv_2004_04032.AnalyticLemmas

/-!
# Energy Ordering and Extremal Bounds for Pairs of Even Directed Cycles

Formalization of Section 3.1 of Hafeez and Farooq (`arXiv:2004.04032v1`), establishing energy
monotonicity, extremal bounds, and complete ordering chains for pairs of even directed cycles.

## Main declarations

* `pairEnergy`, `pairEnergy_comm`, `cycleEnergy_mono_even`, `negCycleEnergy_strictMono_even`,
  `stepFourUp`, `stepFourDown`, `chain_map_strictAntiOn`, `chain_step_four_strictAntiOn`,
  `chain_step_four_strictMonoOn`, `cor1`, `l1_*`–`l4_*`, `cor2_repaired`, `lem12_*`–`lem15_*`,
  `cor3_repaired`, `even_extremal_le`, and Section 3.1 discrepancy counterexamples.

## Source correspondence

`main.tex` (Section 3.1, `arXiv:2004.04032v1`): Cor. 3.1 (`cor1`),
Lemmas 3.2–3.5 (`l1_*`–`l4_*`), Cor. 3.6 (`cor2_repaired`), Lemmas 3.7–3.10 (`lem12_*`–
`lem15_*`), Cor. 3.11 (`cor3_repaired`), Thm. 3.12 (`even_extremal_le`; graph-level theorem in
`BicyclicOrdering.lean`). Concrete Thm. 3.13 complete chains live in `EvenCycleOrdering.lean`.

## Formalization notes

* **Lemmas 3.2, 3.5 & Cor. 3.6(ii)–(iii)**: `E(D_n^s[r⁻, n - r])` / `n - r - 1` is max at `r = 4`
  on `[2, n / 2]`, but on `[2, n - 2]` max is `n - 2` / `n - 3` (`l1_counterexample`,
  `l4_counterexample`, `cor2_ii_counterexample`, `cor2_iii_counterexample`).
* **Lemmas 3.3(i), 3.4(i)**: for `r ≡ 0 (4)`, `E(D_n^s[r, (n - r)⁻])` increases (`r = 4` is min,
  not `n - 4`/`n - 5`: `l2_prose_counterexample`, `l3_prose_counterexample`).
* **Lemmas 3.8, 3.9 & Cor. 3.11(ii)–(iii)**: for `r ≡ 2 (4)`, `E(D_n^s[r⁻, (n - r)⁻])` increases
  (`r = 2` is min, `r = 4` is max: `lem13_counterexample`, `lem14_counterexample`,
  `cor3_ii_counterexample`, `cor3_iii_counterexample`).
-/

@[expose] public section

open scoped Real

namespace Papers.arxiv_2004_04032

/-! ### Cycle-Pair Energy and Even-Cycle Monotonicity -/

/-- Spectral energy of a pair of directed cycles of lengths `p, q` and signs `σ₁, σ₂ : ℤˣ`. -/
noncomputable def pairEnergy (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) : ℝ :=
  cycleEnergy p σ₁ + cycleEnergy q σ₂

/-- Definitional unfolding of `pairEnergy`. -/
lemma pairEnergy_def (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) :
    pairEnergy p σ₁ q σ₂ = cycleEnergy p σ₁ + cycleEnergy q σ₂ := rfl

/-- Symmetry of `pairEnergy` under swapping the two cycles. -/
theorem pairEnergy_comm (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) :
    pairEnergy p σ₁ q σ₂ = pairEnergy q σ₂ p σ₁ := add_comm _ _

/-- `pairEnergy` is nonnegative whenever both cycle lengths are at least `2`. -/
theorem pairEnergy_nonneg {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (σ₁ σ₂ : ℤˣ) :
    0 ≤ pairEnergy p σ₁ q σ₂ := add_nonneg (cycleEnergy_nonneg hp σ₁) (cycleEnergy_nonneg hq σ₂)

@[simp] theorem pairEnergy_pos_pos (p q : ℕ) :
    pairEnergy p 1 q 1 = posCycleEnergy p + posCycleEnergy q := rfl
@[simp] theorem pairEnergy_pos_neg (p q : ℕ) :
    pairEnergy p 1 q (-1) = posCycleEnergy p + negCycleEnergy q := by simp [pairEnergy_def]
@[simp] theorem pairEnergy_neg_pos (p q : ℕ) :
    pairEnergy p (-1) q 1 = negCycleEnergy p + posCycleEnergy q := by simp [pairEnergy_def]
@[simp] theorem pairEnergy_neg_neg (p q : ℕ) :
    pairEnergy p (-1) q (-1) = negCycleEnergy p + negCycleEnergy q := by simp [pairEnergy_def]

private lemma posCycleEnergy_eq_cot_real {r : ℕ} (hr : r % 4 = 0) :
    posCycleEnergy r = 2 * Real.cot (π / (r : ℝ)) := posCycleEnergy_eq_cot_of_mod_four_eq_zero hr
private lemma posCycleEnergy_eq_csc_real {r : ℕ} (hr : r % 4 = 2) :
    posCycleEnergy r = 2 * (1 / Real.sin (π / (r : ℝ))) := by
  rw [posCycleEnergy_eq_csc_of_mod_four_eq_two hr]; ring
private lemma negCycleEnergy_eq_csc_real {r : ℕ} (hr : r % 4 = 0) :
    negCycleEnergy r = 2 * (1 / Real.sin (π / (r : ℝ))) := by
  rw [negCycleEnergy_eq_csc_of_mod_four_eq_zero hr]; ring
private lemma negCycleEnergy_eq_cot_real {r : ℕ} (hr : r % 4 = 2) :
    negCycleEnergy r = 2 * Real.cot (π / (r : ℝ)) := negCycleEnergy_eq_cot_of_mod_four_eq_two hr

@[simp] private theorem posCycleEnergy_six : posCycleEnergy 6 = 4 := by
  rw [posCycleEnergy_eq_csc_of_mod_four_eq_two (by decide),
    show Real.pi / (6 : ℕ) = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]; norm_num

private lemma inv_sin_pi_div_lt_of_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    1 / Real.sin (π / (a : ℝ)) < 1 / Real.sin (π / (b : ℝ)) :=
  inv_sin_pi_div_strictMonoOn (Nat.ofNat_le_cast.mpr ha)
    (Nat.ofNat_le_cast.mpr (by omega : 2 ≤ b)) (by exact_mod_cast hab)

private lemma inv_sin_pi_div_lt_cot_pi_div_add_two {z : ℝ} (hz : 6 ≤ z) :
    1 / Real.sin (π / z) < Real.cot (π / (z + 2)) := by
  have hx_pos : 0 < π / z := div_pos Real.pi_pos (by linarith)
  have hpi_lt := Real.pi_lt_d4; have hpi_gt := Real.pi_gt_d4
  have hx_lt_one : π / z < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsq_lt : (π / z) ^ 2 < 1 := by
    have hp := pow_lt_pow_left₀ hx_lt_one hx_pos.le two_ne_zero; linarith
  have hinv_lt := one_div_lt_one_div_of_lt (by nlinarith : 0 < π / z - (π / z) ^ 3 / 6)
    (Real.sin_gt_sub_cube hx_pos)
  have hpi_sq : π ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_lt Real.pi_pos.le two_ne_zero
  have hden_pos : 0 < 6 * z ^ 2 - π ^ 2 := by
    have hsq_ge : (6 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz 2; nlinarith
  have hrew : 1 / (π / z - (π / z) ^ 3 / 6) = z / π + π * z / (6 * z ^ 2 - π ^ 2) := by
    have hz_ne : z ≠ 0 := by linarith
    have hden_eq : π / z - (π / z) ^ 3 / 6 = π * (6 * z ^ 2 - π ^ 2) / (6 * z ^ 3) := by
      field_simp [hz_ne]
    rw [hden_eq, one_div_div]; field_simp [Real.pi_ne_zero, hden_pos.ne', hz_ne]; ring
  have hrat : π * z / (6 * z ^ 2 - π ^ 2) ≤ π * 6 / (6 * 6 ^ 2 - π ^ 2) :=
    inequality_repaired hz (by norm_num) (by norm_num) (by nlinarith)
  have hrat_num : π * 6 / (6 * (6 : ℝ) ^ 2 - π ^ 2) < 0.092 := by
    rw [div_lt_iff₀ (by nlinarith)]; nlinarith
  have hcot_lb := (lem7 (z := π / (z + 2)) ⟨div_pos Real.pi_pos (by linarith),
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)⟩).1
  have h1 : π / (z + 2) ≤ π / 8 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hgap : (0.63 : ℝ) < 2 / π := by rw [lt_div_iff₀ Real.pi_pos]; linarith
  have hy_inv : 1 / (π / (z + 2)) = z / π + 2 / π := by rw [one_div_div]; ring
  linarith

private lemma posCycleEnergy_step_two_le {r : ℕ} (hr2 : 2 ≤ r) (heven : r % 2 = 0) :
    posCycleEnergy r ≤ posCycleEnergy (r + 2) := by
  rcases show r % 4 = 0 ∨ r % 4 = 2 by omega with h0 | h2
  · rw [posCycleEnergy_eq_cot_real h0, posCycleEnergy_eq_csc_real (by omega)]
    have h1 := cot_lt_inv_sin_of_ge_two (show (2 : ℝ) ≤ r by exact_mod_cast hr2)
    have h2' := inv_sin_pi_div_lt_of_lt hr2 (by omega : r < r + 2); linarith
  · rcases eq_or_lt_of_le hr2 with rfl | hr_gt
    · simp
    · rw [posCycleEnergy_eq_csc_real h2, posCycleEnergy_eq_cot_real (by omega)]
      have h := inv_sin_pi_div_lt_cot_pi_div_add_two
        (show (6 : ℝ) ≤ r by exact_mod_cast (by omega : 6 ≤ r))
      push_cast at h ⊢; linarith

private lemma negCycleEnergy_step_two_lt {r : ℕ} (hr2 : 2 ≤ r) (heven : r % 2 = 0) :
    negCycleEnergy r < negCycleEnergy (r + 2) := by
  rcases show r % 4 = 0 ∨ r % 4 = 2 by omega with h0 | h2
  · rcases show r = 4 ∨ 8 ≤ r by omega with rfl | hr8
    · rw [negCycleEnergy_four, negCycleEnergy_eq_cot_of_mod_four_eq_two (by decide),
        show Real.pi / (6 : ℕ) = Real.pi / 6 by push_cast; ring,
        Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
      linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3)]
    · rw [negCycleEnergy_eq_csc_real h0, negCycleEnergy_eq_cot_real (by omega)]
      have h := inv_sin_pi_div_lt_cot_pi_div_add_two
        (show (6 : ℝ) ≤ r by exact_mod_cast (by omega : 6 ≤ r))
      push_cast at h ⊢; linarith
  · rw [negCycleEnergy_eq_cot_real h2, negCycleEnergy_eq_csc_real (by omega)]
    have h1 := cot_lt_inv_sin_of_ge_two (show (2 : ℝ) ≤ r by exact_mod_cast hr2)
    have h2' := inv_sin_pi_div_lt_of_lt hr2 (by omega : r < r + 2); linarith

/-- Both `posCycleEnergy` and `negCycleEnergy` are monotone increasing on even integers `≥ 2`. -/
theorem cycleEnergy_mono_even {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (ha_even : a % 2 = 0) (hb_even : b % 2 = 0) (σ : ℤˣ) :
    cycleEnergy a σ ≤ cycleEnergy b σ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩; subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (by omega) (by omega)
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [cycleEnergy_one] at ihk ⊢
      exact ihk.trans (posCycleEnergy_step_two_le (by omega) (by omega))
    · simp only [cycleEnergy_neg_one] at ihk ⊢
      exact ihk.trans (negCycleEnergy_step_two_lt (by omega) (by omega)).le

/-- On even integers `≥ 2`, `negCycleEnergy` is strictly increasing. -/
theorem negCycleEnergy_strictMono_even {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (ha_even : a % 2 = 0) (hb_even : b % 2 = 0) : negCycleEnergy a < negCycleEnergy b := by
  have hmono := cycleEnergy_mono_even (by omega : 2 ≤ a + 2) (by omega) (by omega) hb_even (-1)
  simp only [cycleEnergy_neg_one] at hmono
  exact (negCycleEnergy_step_two_lt ha ha_even).trans_le hmono

/-! ### Step-4 Progressions and `List.IsChain` Ordering Infrastructure -/

/-- Ascending step-4 arithmetic progression `[a, a + 4, ..., ≤ b]`. -/
def stepFourUp (a b : ℕ) : List ℕ :=
  if a ≤ b then (List.range ((b - a) / 4 + 1)).map fun k ↦ a + 4 * k else []

/-- Descending step-4 arithmetic progression `[a, a - 4, ..., ≥ b]`. -/
def stepFourDown (a b : ℕ) : List ℕ := (stepFourUp b a).reverse

/-- Membership characterization for `stepFourUp a b`. -/
lemma mem_stepFourUp {a b x : ℕ} : x ∈ stepFourUp a b ↔ a ≤ x ∧ x ≤ b ∧ (x - a) % 4 = 0 := by
  unfold stepFourUp; split_ifs with hab
  · simp only [List.mem_map, List.mem_range]
    refine ⟨by rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by omega, by simp⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    exact ⟨(x - a) / 4, by have := Nat.div_le_div_right (c := 4) (by omega : x - a ≤ b - a); omega,
      by omega⟩
  · simp only [List.not_mem_nil, false_iff]; rintro ⟨hax, hxb, -⟩; omega

/-- Membership characterization for `stepFourDown a b`. -/
lemma mem_stepFourDown {a b x : ℕ} :
    x ∈ stepFourDown a b ↔ b ≤ x ∧ x ≤ a ∧ (x - b) % 4 = 0 := by
  simp only [stepFourDown, List.mem_reverse, mem_stepFourUp]

/-- Nonemptiness of `stepFourUp a b` when `a ≤ b`. -/
lemma stepFourUp_ne_nil {a b : ℕ} (h : a ≤ b) : stepFourUp a b ≠ [] := by simp [stepFourUp, h]
/-- Nonemptiness of `stepFourDown a b` when `b ≤ a`. -/
lemma stepFourDown_ne_nil {a b : ℕ} (h : b ≤ a) : stepFourDown a b ≠ [] := by
  simp [stepFourDown, stepFourUp_ne_nil h]
/-- Initial element `a` of `stepFourUp a b` when `a ≤ b`. -/
lemma stepFourUp_head? {a b : ℕ} (h : a ≤ b) : (stepFourUp a b).head? = some a := by
  simp [stepFourUp, h, List.range_succ_eq_map]
/-- Final element `b` of `stepFourUp a b` when `a ≤ b` and `(b - a) % 4 = 0`. -/
lemma stepFourUp_getLast? {a b : ℕ} (h : a ≤ b) (hmod : (b - a) % 4 = 0) :
    (stepFourUp a b).getLast? = some b := by
  simp only [stepFourUp, h, ↓reduceIte, List.getLast?_map, List.getLast?_range,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, Option.map_some]
  congr 1; omega
/-- Initial element `a` of `stepFourDown a b` when `b ≤ a` and `(a - b) % 4 = 0`. -/
lemma stepFourDown_head? {a b : ℕ} (h : b ≤ a) (hmod : (a - b) % 4 = 0) :
    (stepFourDown a b).head? = some a := by
  rw [stepFourDown, List.head?_reverse]; exact stepFourUp_getLast? h hmod
/-- Final element `b` of `stepFourDown a b` when `b ≤ a`. -/
lemma stepFourDown_getLast? {a b : ℕ} (h : b ≤ a) : (stepFourDown a b).getLast? = some b := by
  rw [stepFourDown, List.getLast?_reverse]; exact stepFourUp_head? h

/-- Cons decomposition of `stepFourDown a b` when `b + 4 ≤ a` and `(a - b) % 4 = 0`. -/
lemma stepFourDown_concat {a b : ℕ} (h : b + 4 ≤ a) (hmod : (a - b) % 4 = 0) :
    stepFourDown a b = a :: stepFourDown (a - 4) b := by
  have hdiv : (a - b) / 4 + 1 = ((a - 4 - b) / 4 + 1) + 1 := by omega
  simp only [stepFourDown, stepFourUp, show b ≤ a by omega, show b ≤ a - 4 by omega, ↓reduceIte,
    hdiv, List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  congr 1; omega

/-- Strict `<` chain property of `stepFourUp a b`. -/
lemma stepFourUp_isChain_lt (a b : ℕ) : (stepFourUp a b).IsChain (· < ·) := by
  unfold stepFourUp; split_ifs with hab
  · rw [List.isChain_map]
    have hlt : (List.range ((b - a) / 4 + 1)).IsChain (· < ·) := by
      rw [List.isChain_iff_getElem]; intro i hi
      simp only [List.length_range] at hi; simp only [List.getElem_range]; omega
    exact hlt.imp fun _ _ h ↦ by omega
  · simp

/-- Strict `>` chain property of `stepFourDown a b`. -/
lemma stepFourDown_isChain_gt (a b : ℕ) : (stepFourDown a b).IsChain (· > ·) := by
  unfold stepFourDown; rw [List.isChain_reverse]; exact stepFourUp_isChain_lt b a

/-- Mapping a strictly increasing list through a strictly antitone function gives a `>` chain. -/
theorem chain_map_strictAntiOn {l : List ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hl : l.IsChain (· < ·)) (hs : ∀ x ∈ l, (x : ℝ) ∈ s) (hf : StrictAntiOn f s) :
    (l.map fun x : ℕ ↦ f (x : ℝ)).IsChain (· > ·) := by
  rw [List.isChain_map]
  exact hl.imp_of_mem_imp fun {a b} ha hb hab ↦ hf (hs a ha) (hs b hb) (by exact_mod_cast hab)

private lemma chain_map_strictMonoOn_down {l : List ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hl : l.IsChain (· > ·)) (hs : ∀ x ∈ l, (x : ℝ) ∈ s) (hf : StrictMonoOn f s) :
    (l.map fun x : ℕ ↦ f (x : ℝ)).IsChain (· > ·) := by
  rw [List.isChain_map]
  exact hl.imp_of_mem_imp fun {a b} ha hb hab ↦ hf (hs b hb) (hs a ha) (by exact_mod_cast hab)

/-- Ascending step-4 chain with a strictly antitone energy formula on `[a, b]`. -/
theorem chain_step_four_strictAntiOn {a b : ℕ} {g : ℕ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hs : ∀ x, a ≤ x → x ≤ b → (x - a) % 4 = 0 → (x : ℝ) ∈ s)
    (heq : ∀ x, a ≤ x → x ≤ b → (x - a) % 4 = 0 → g x = f (x : ℝ))
    (hf : StrictAntiOn f s) : ((stepFourUp a b).map g).IsChain (· > ·) := by
  rw [List.map_congr_left (g := fun x : ℕ ↦ f (x : ℝ)) fun x hx ↦
    by rcases mem_stepFourUp.mp hx with ⟨h1, h2, h3⟩; exact heq x h1 h2 h3]
  exact chain_map_strictAntiOn (stepFourUp_isChain_lt a b)
    (fun x hx ↦ by rcases mem_stepFourUp.mp hx with ⟨h1, h2, h3⟩; exact hs x h1 h2 h3) hf

/-- Descending step-4 chain with a strictly monotone energy formula on `[b, a]`. -/
theorem chain_step_four_strictMonoOn {a b : ℕ} {g : ℕ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hs : ∀ x, b ≤ x → x ≤ a → (x - b) % 4 = 0 → (x : ℝ) ∈ s)
    (heq : ∀ x, b ≤ x → x ≤ a → (x - b) % 4 = 0 → g x = f (x : ℝ))
    (hf : StrictMonoOn f s) : ((stepFourDown a b).map g).IsChain (· > ·) := by
  rw [List.map_congr_left (g := fun x : ℕ ↦ f (x : ℝ)) fun x hx ↦
    by rcases mem_stepFourDown.mp hx with ⟨h1, h2, h3⟩; exact heq x h1 h2 h3]
  exact chain_map_strictMonoOn_down (stepFourDown_isChain_gt a b)
    (fun x hx ↦ by rcases mem_stepFourDown.mp hx with ⟨h1, h2, h3⟩; exact hs x h1 h2 h3) hf

private lemma chain_head_ge_of_gt {l : List ℝ} {h : ℝ}
    (hl : l.IsChain (· > ·)) (hh : l.head? = some h) : ∀ x ∈ l, x ≤ h := by
  have hrel : ∀ {a : ℝ} {t : List ℝ}, (a :: t).IsChain (fun x y : ℝ ↦ y ≤ x) →
      ∀ x ∈ a :: t, x ≤ a := by
    intro a t hat; induction t generalizing a with
    | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
    | cons b s ih =>
      rw [List.isChain_cons_cons] at hat; intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_rfl
      · exact (ih hat.2 x hm).trans hat.1
  cases l with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    exact hrel (hl.imp fun _ _ hlt ↦ le_of_lt hlt)

private lemma chain_gt_to_ge {l : List ℝ} (h : l.IsChain (· > ·)) : l.IsChain (· ≥ ·) :=
  h.imp fun _ _ hgt ↦ le_of_lt hgt

private lemma join_eq_ge {l₁ l₂ : List ℝ} {u v : ℝ} (h₁ : l₁.IsChain (· ≥ ·))
    (h₂ : l₂.IsChain (· > ·)) (hl : l₁.getLast? = some u) (hh : l₂.head? = some v) (huv : u ≥ v) :
    (l₁ ++ l₂).IsChain (· ≥ ·) := by
  refine h₁.append (chain_gt_to_ge h₂) fun x hx y hy ↦ ?_
  rw [hl] at hx; rw [hh] at hy; simp only [Option.mem_some] at hx hy; subst hx; subst hy; exact huv

private lemma map_up_hl {a b : ℕ} {f : ℕ → ℝ} (ha : a ≤ b) (hb : (b - a) % 4 = 0) :
    ((stepFourUp a b).map f).head? = some (f a) ∧
    ((stepFourUp a b).map f).getLast? = some (f b) :=
  ⟨by rw [List.head?_map, stepFourUp_head? ha]; rfl,
   by rw [List.getLast?_map, stepFourUp_getLast? ha hb]; rfl⟩

private lemma map_down_hl {a b : ℕ} {f : ℕ → ℝ} (hb : b ≤ a) (ha : (a - b) % 4 = 0) :
    ((stepFourDown a b).map f).head? = some (f a) ∧
    ((stepFourDown a b).map f).getLast? = some (f b) :=
  ⟨by rw [List.head?_map, stepFourDown_head? hb ha]; rfl,
   by rw [List.getLast?_map, stepFourDown_getLast? hb]; rfl⟩

private lemma cast_half_eq {n : ℕ} (hn : n % 2 = 0) : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  have h : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) = n)
  linarith

private lemma cast_half_sub {n k : ℕ} (hn : n % 2 = 0) (hk : k ≤ n / 2) :
    ((n / 2 - k : ℕ) : ℝ) = (n : ℝ) / 2 - (k : ℝ) := by rw [Nat.cast_sub hk, cast_half_eq hn]

private lemma mem_Icc_half {n x : ℕ} (hx : 2 ≤ x) (hxn : 2 * x ≤ n) :
    (x : ℝ) ∈ Set.Icc (2 : ℝ) ((n : ℝ) / 2) :=
  ⟨by exact_mod_cast hx, by linarith [show (2 * x : ℝ) ≤ n by exact_mod_cast hxn]⟩

private lemma pair_sym_min {n r : ℕ} (hrn : r ≤ n) (f : ℕ → ℝ) :
    f r + f (n - r) = f (min r (n - r)) + f (n - min r (n - r)) := by
  rcases le_or_gt r (n - r) with hle | hgt
  · rw [min_eq_left hle]
  · rw [min_eq_right hgt.le, show n - (n - r) = r by omega, add_comm]

private lemma lem3_sym_le {n a b : ℕ} (hn4 : 4 < n) (ha : 2 ≤ a) (hab : a ≤ b) (hbn : 2 * b ≤ n) :
    2 * (1 / Real.sin (π / (b : ℝ)) + 1 / Real.sin (π / ((n : ℝ) - b))) ≤
      2 * (1 / Real.sin (π / (a : ℝ)) + 1 / Real.sin (π / ((n : ℝ) - a))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (lem3 (by exact_mod_cast hn4) (mem_Icc_half ha (by omega)) (mem_Icc_half (by omega) hbn)
      (by exact_mod_cast hlt)).le

private lemma half_csc_chain {n a b : ℕ} (hn5 : 5 < n) (hb : b ≤ n / 2) (f : ℕ → ℝ)
    (hf : ∀ x, a ≤ x → x ≤ b → (x - a) % 4 = 0 →
      2 ≤ x ∧ f x = 2 * (1 / Real.sin (π / (x : ℝ)) + 1 / Real.sin (π / ((n : ℝ) - x)))) :
    ((stepFourUp a b).map f).IsChain (· > ·) :=
  chain_step_four_strictAntiOn (f := fun z : ℝ ↦ 2 * (1 / Real.sin (π / z) +
    1 / Real.sin (π / ((n : ℝ) - z)))) (s := Set.Icc 2 ((n : ℝ) / 2))
    (fun x hax hxb hmod ↦ mem_Icc_half (hf x hax hxb hmod).1 (by omega))
    (fun x hax hxb hmod ↦ (hf x hax hxb hmod).2) (lem3 (by exact_mod_cast (by omega : 4 < n)))

private lemma half_cot_chain {n a b : ℕ} (hn5 : 5 < n) (ha : a ≤ n / 2) (f : ℕ → ℝ)
    (hf : ∀ x, b ≤ x → x ≤ a → (x - b) % 4 = 0 →
      2 ≤ x ∧ f x = 2 * (Real.cot (π / (x : ℝ)) + Real.cot (π / ((n : ℝ) - x)))) :
    ((stepFourDown a b).map f).IsChain (· > ·) :=
  chain_step_four_strictMonoOn (f := fun z : ℝ ↦ 2 * (Real.cot (π / z) +
    Real.cot (π / ((n : ℝ) - z)))) (s := Set.Icc 2 ((n : ℝ) / 2))
    (fun x hbx hxa hmod ↦ mem_Icc_half (hf x hbx hxa hmod).1 (by omega))
    (fun x hbx hxa hmod ↦ (hf x hbx hxa hmod).2) (lem1 (by exact_mod_cast (by omega : 4 < n))).1

private lemma half_append_gt {a₁ b₁ a₂ b₂ : ℕ} {f : ℕ → ℝ}
    (ha₁ : a₁ ≤ b₁) (hb₁ : (b₁ - a₁) % 4 = 0) (ha₂ : b₂ ≤ a₂) (hb₂ : (a₂ - b₂) % 4 = 0)
    (h₁ : ((stepFourUp a₁ b₁).map f).IsChain (· > ·))
    (h₂ : ((stepFourDown a₂ b₂).map f).IsChain (· > ·)) (hjump : f a₂ < f b₁) :
    ((stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map f).IsChain (· > ·) := by
  rw [List.map_append]; refine h₁.append h₂ fun x hx y hy ↦ ?_
  rw [(map_up_hl ha₁ hb₁).2] at hx; rw [(map_down_hl ha₂ hb₂).1] at hy
  simp only [Option.mem_some] at hx hy; subst hx; subst hy; exact hjump

private lemma half_cot_lt_csc_jump {n a b : ℕ} (hn5 : 5 < n) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a < b) (hbn : 2 * b ≤ n) :
    2 * (Real.cot (π / (b : ℝ)) + Real.cot (π / ((n : ℝ) - b))) <
      2 * (1 / Real.sin (π / (a : ℝ)) + 1 / Real.sin (π / ((n : ℝ) - a))) := by
  have h1s := cot_lt_inv_sin_of_ge_two (show (2 : ℝ) ≤ b by exact_mod_cast hb)
  have h2s := cot_lt_inv_sin_of_ge_two (z := (n : ℝ) - b)
    (by linarith [show (b + 2 : ℝ) ≤ n by exact_mod_cast (by omega : b + 2 ≤ n)])
  have hlt := lem3 (by exact_mod_cast (by omega : 4 < n)) (mem_Icc_half ha (by omega))
    (mem_Icc_half hb hbn) (by exact_mod_cast hab)
  linarith

private lemma cot_mid_lt_csc_mid_shift {n : ℝ} (hn : 10 ≤ n) :
    2 * (Real.cot (π / (n / 2 - 3)) + Real.cot (π / (n / 2 + 3))) <
      2 * (1 / Real.sin (π / (n / 2 - 1)) + 1 / Real.sin (π / (n / 2 + 1))) := by
  have hc : ∀ z : ℝ, 2 ≤ z → Real.cot (π / z) < z / π := fun z hz ↦ by
    have hx : π / z ∈ Set.Ioc 0 (π / 2) :=
      ⟨div_pos Real.pi_pos (by linarith), div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hz⟩
    have h := (lem7 hx).2; rw [one_div_div] at h; linarith [hx.1]
  have hs : ∀ z : ℝ, 1 < z → z / π ≤ 1 / Real.sin (π / z) := fun z hz ↦ by
    have hpos : 0 < π / z := div_pos Real.pi_pos (by linarith)
    calc z / π = 1 / (π / z) := by rw [one_div_div]
      _ ≤ 1 / Real.sin (π / z) := one_div_le_one_div_of_le
        (Real.sin_pos_of_pos_of_lt_pi hpos (div_lt_self Real.pi_pos hz)) (Real.sin_le hpos.le)
  have hc1 := hc (n / 2 - 3) (by linarith); have hc2 := hc (n / 2 + 3) (by linarith)
  have hs1 := hs (n / 2 - 1) (by linarith); have hs2 := hs (n / 2 + 1) (by linarith)
  have heq : 2 * ((n / 2 - 3) / π + (n / 2 + 3) / π) =
      2 * ((n / 2 - 1) / π + (n / 2 + 1) / π) := by ring
  linarith

private lemma half_max_of_append {a₁ b₁ a₂ b₂ : ℕ} {f : ℕ → ℝ} (ha₁ : a₁ ≤ b₁)
    (hch : ((stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map f).IsChain (· > ·))
    {k : ℕ} (hk : k ∈ stepFourUp a₁ b₁ ∨ k ∈ stepFourDown a₂ b₂) : f k ≤ f a₁ := by
  have hhead : ((stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map f).head? = some (f a₁) := by
    rw [List.map_append, List.head?_append_of_ne_nil _ (by simp [stepFourUp_ne_nil ha₁]),
      List.head?_map, stepFourUp_head? ha₁]; rfl
  exact chain_head_ge_of_gt hch hhead _ (List.mem_map.mpr ⟨k, List.mem_append.mpr hk, rfl⟩)

/-! ### Positive-Positive Even Cycle Ordering (`cor1`) -/

private lemma cor1_even_aux {n r : ℕ} (hn4 : 4 ≤ n) (hn_even : n % 2 = 0)
    (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) (hr_even : r % 2 = 0) :
    posCycleEnergy r + posCycleEnergy (n - r) ≤ posCycleEnergy 2 + posCycleEnergy (n - 2) := by
  rcases show n % 4 = 0 ∨ n % 4 = 2 by omega with hn0 | hn2
  · rcases show n = 4 ∨ 8 ≤ n by omega with rfl | hn8
    · rcases show r = 2 by omega with rfl; exact le_rfl
    · let k := min r (n - r)
      have hk_sym := pair_sym_min (by omega : r ≤ n) (fun x ↦ 1 / Real.sin (π / (x : ℝ)))
      rw [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : k ≤ n)] at hk_sym
      rw [posCycleEnergy_eq_csc_real (by decide : (2 : ℕ) % 4 = 2),
        posCycleEnergy_eq_csc_real (by omega : (n - 2) % 4 = 2), Nat.cast_sub (by omega : 2 ≤ n)]
      rcases show r % 4 = 0 ∨ r % 4 = 2 by omega with hr0 | hr2m
      · rw [posCycleEnergy_eq_cot_real hr0, posCycleEnergy_eq_cot_real (by omega : (n - r) % 4 = 0),
          Nat.cast_sub (by omega : r ≤ n)]
        have hc1 := cot_lt_inv_sin_of_ge_two (show (2 : ℝ) ≤ r by exact_mod_cast hr2)
        have hc2 := cot_lt_inv_sin_of_ge_two (z := (n : ℝ) - r)
          (by linarith [show (r + 2 : ℝ) ≤ n by exact_mod_cast (by omega : r + 2 ≤ n)])
        have hlem := lem3_sym_le (by omega : 4 < n) (by omega : 2 ≤ 4) (by omega : 4 ≤ k) (by omega)
        have htop := csc_four_add_csc_lt_two_add_csc (show (8 : ℝ) ≤ n by exact_mod_cast hn8)
        rw [← hk_sym] at hlem; push_cast at hlem htop ⊢; linarith
      · rw [posCycleEnergy_eq_csc_real hr2m,
          posCycleEnergy_eq_csc_real (by omega : (n - r) % 4 = 2), Nat.cast_sub (by omega : r ≤ n)]
        have hlem := lem3_sym_le (by omega : 4 < n) (by omega : 2 ≤ 2) (by omega : 2 ≤ k) (by omega)
        rw [← hk_sym] at hlem; push_cast at hlem ⊢; linarith
  · rcases show n = 6 ∨ 10 ≤ n by omega with rfl | hn10
    · rcases show r = 2 ∨ r = 4 by omega with rfl | rfl <;> simp
    · have hlem2 : ∀ x, 2 ≤ x → x ≤ n - 2 → x % 4 = 2 → posCycleEnergy x +
          posCycleEnergy (n - x) ≤ posCycleEnergy 2 + posCycleEnergy (n - 2) := by
        intro x hx2 hxn hx2m
        rw [posCycleEnergy_eq_csc_real hx2m,
          posCycleEnergy_eq_cot_real (by omega : (n - x) % 4 = 0),
          posCycleEnergy_eq_csc_real (by decide : (2 : ℕ) % 4 = 2),
          posCycleEnergy_eq_cot_real (by omega : (n - 2) % 4 = 0),
          Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : x ≤ n)]
        rcases eq_or_lt_of_le hx2 with rfl | hx_gt
        · push_cast; exact le_rfl
        · have hanti := lem2 (n := (n : ℝ))
            (a := 2) (b := x) ⟨le_rfl, by linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]⟩
            ⟨by exact_mod_cast hx2,
             by linarith [show (x + 2 : ℝ) ≤ n by exact_mod_cast (by omega : x + 2 ≤ n)]⟩
            (by exact_mod_cast hx_gt)
          push_cast at hanti ⊢; linarith
      rcases show r % 4 = 2 ∨ r % 4 = 0 by omega with hr2m | hr0
      · exact hlem2 r hr2 hrn hr2m
      · have h := hlem2 (n - r) (by omega) (by omega) (by omega)
        rw [show n - (n - r) = r by omega] at h; linarith

/-- Maximal positive-positive even-cycle pair energy: `E(C_2) + E(C_{n-2})` (when `n` is even)
and `E(C_2) + E(C_{n-3})` (when `n` is odd) maximize `E(C_r) + E(C_{n-r})` (resp.
`E(C_r) + E(C_{n-r-1})`) for even `r ∈ [2, n - 2]` and `4 ≤ n`. -/
theorem cor1 {n r : ℕ} (hn : 4 ≤ n) (hr_even : r % 2 = 0)
    (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) :
    (n % 2 = 0 → posCycleEnergy r + posCycleEnergy (n - r) ≤
        posCycleEnergy 2 + posCycleEnergy (n - 2)) ∧
      (n % 2 = 1 → posCycleEnergy r + posCycleEnergy (n - r - 1) ≤
        posCycleEnergy 2 + posCycleEnergy (n - 3)) :=
  ⟨fun hn_even ↦ cor1_even_aux hn hn_even hr2 hrn hr_even, fun hn_odd ↦ by
    have h := cor1_even_aux (n := n - 1) (r := r) (by omega) (by omega) hr2 (by omega) hr_even
    simpa only [show n - 1 - r = n - r - 1 by omega, show n - 1 - 2 = n - 3 by omega] using h⟩

/-! ### Mixed-Sign Even Cycle Ordering (`l1`–`l4`, `cor2_repaired`) -/

private lemma l1_posNeg_csc {n a b : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (ha : a % 4 = 2) (hb : b ≤ n / 2) :
    ((stepFourUp a b).map fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) :=
  half_csc_chain hn5 hb _ fun x hax hxb hmod ↦ ⟨by omega, by
    rw [posCycleEnergy_eq_csc_real (by omega), negCycleEnergy_eq_csc_real (by omega),
      Nat.cast_sub (by omega : x ≤ n)]; ring⟩

private lemma l1_posNeg_cot {n a b : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (hb : b % 4 = 0) (ha : a ≤ n / 2) (hb4 : 4 ≤ b) :
    ((stepFourDown a b).map fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) :=
  half_cot_chain hn5 ha _ fun x hbx hxa hmod ↦ ⟨by omega, by
    rw [posCycleEnergy_eq_cot_real (by omega), negCycleEnergy_eq_cot_real (by omega),
      Nat.cast_sub (by omega : x ≤ n)]; ring⟩

private lemma l1_negPos_csc {n a b : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (ha : a % 4 = 0) (hb : b ≤ n / 2) (ha4 : 4 ≤ a) :
    ((stepFourUp a b).map fun r ↦ negCycleEnergy r + posCycleEnergy (n - r)).IsChain (· > ·) :=
  half_csc_chain hn5 hb _ fun x hax hxb hmod ↦ ⟨by omega, by
    rw [negCycleEnergy_eq_csc_real (by omega), posCycleEnergy_eq_csc_real (by omega),
      Nat.cast_sub (by omega : x ≤ n)]; ring⟩

private lemma l1_negPos_cot {n a b : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (hb : b % 4 = 2) (ha : a ≤ n / 2) :
    ((stepFourDown a b).map fun r ↦ negCycleEnergy r + posCycleEnergy (n - r)).IsChain (· > ·) :=
  half_cot_chain hn5 ha _ fun x hbx hxa hmod ↦ ⟨by omega, by
    rw [negCycleEnergy_eq_cot_real (by omega), posCycleEnergy_eq_cot_real (by omega),
      Nat.cast_sub (by omega : x ≤ n)]; ring⟩

/-- Strictly decreasing positive-negative even-cycle diagonal chain when `5 < n`, `n ≡ 2 (mod 4)`,
and `(n / 2 - 3) ≡ 2 (mod 4)`. -/
theorem l1_posNeg_chain_i {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) (hmid : (n / 2 - 3) % 4 = 2) :
    ((stepFourUp 2 (n / 2 - 3) ++ stepFourDown (n / 2 - 1) 4).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have hn10 : 10 ≤ n := by omega
  refine half_append_gt (by omega) (by omega) (by omega) (by omega)
    (l1_posNeg_csc hn5 hn4 (by decide) (by omega))
    (l1_posNeg_cot hn5 hn4 (by decide) (by omega) (by decide)) ?_
  rw [posCycleEnergy_eq_csc_real hmid,
    negCycleEnergy_eq_csc_real (by omega : (n - (n / 2 - 3)) % 4 = 0),
    posCycleEnergy_eq_cot_real (by omega : (n / 2 - 1) % 4 = 0),
    negCycleEnergy_eq_cot_real (by omega : (n - (n / 2 - 1)) % 4 = 2),
    Nat.cast_sub (by omega : n / 2 - 1 ≤ n), Nat.cast_sub (by omega : n / 2 - 3 ≤ n),
    cast_half_sub (by omega) (by omega : 1 ≤ n / 2),
    cast_half_sub (by omega) (by omega : 3 ≤ n / 2)]
  have hm := cot_mid_lt_csc_mid (show (10 : ℝ) ≤ n by exact_mod_cast hn10)
  push_cast at hm ⊢
  rw [show (n : ℝ) - ((n : ℝ) / 2 - 1) = (n : ℝ) / 2 + 1 by ring,
    show (n : ℝ) - ((n : ℝ) / 2 - 3) = (n : ℝ) / 2 + 3 by ring]
  linarith

/-- Explicit named-endpoint version of `l1_posNeg_chain_i` for `n ≥ 18` (`n ≡ 2 (mod 8)`). -/
theorem l1_posNeg_named_i {n : ℕ} (hn18 : 18 ≤ n) (hn8 : n % 8 = 2) :
    ((stepFourUp 2 ((n - 6) / 2) ++ (n - 2) / 2 :: stepFourDown ((n - 10) / 2) 4).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have h := l1_posNeg_chain_i (by omega : 5 < n) (by omega) (by omega)
  rw [stepFourDown_concat (by omega : 4 + 4 ≤ n / 2 - 1) (by omega),
    show n / 2 - 1 - 4 = (n - 10) / 2 by omega] at h
  simpa only [show n / 2 - 3 = (n - 6) / 2 by omega, show n / 2 - 1 = (n - 2) / 2 by omega] using h

/-- Strictly decreasing negative-positive even-cycle diagonal chain when `5 < n`, `n ≡ 2 (mod 4)`,
and `(n / 2 - 3) ≡ 2 (mod 4)`. -/
theorem l1_negPos_chain_i {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) (hmid : (n / 2 - 3) % 4 = 2) :
    ((stepFourUp 4 (n / 2 - 1) ++ stepFourDown (n / 2 - 3) 2).map
      fun r ↦ negCycleEnergy r + posCycleEnergy (n - r)).IsChain (· > ·) := by
  have hn10 : 10 ≤ n := by omega
  refine half_append_gt (by omega) (by omega) (by omega) (by omega)
    (l1_negPos_csc hn5 hn4 (by decide) (by omega) (by decide))
    (l1_negPos_cot hn5 hn4 (by decide) (by omega)) ?_
  rw [negCycleEnergy_eq_csc_real (by omega : (n / 2 - 1) % 4 = 0),
    posCycleEnergy_eq_csc_real (by omega : (n - (n / 2 - 1)) % 4 = 2),
    negCycleEnergy_eq_cot_real hmid,
    posCycleEnergy_eq_cot_real (by omega : (n - (n / 2 - 3)) % 4 = 0),
    Nat.cast_sub (by omega : n / 2 - 3 ≤ n), Nat.cast_sub (by omega : n / 2 - 1 ≤ n),
    cast_half_sub (by omega) (by omega : 3 ≤ n / 2),
    cast_half_sub (by omega) (by omega : 1 ≤ n / 2)]
  have hm := cot_mid_lt_csc_mid_shift (show (10 : ℝ) ≤ n by exact_mod_cast hn10)
  push_cast at hm ⊢
  rw [show (n : ℝ) - ((n : ℝ) / 2 - 1) = (n : ℝ) / 2 + 1 by ring,
    show (n : ℝ) - ((n : ℝ) / 2 - 3) = (n : ℝ) / 2 + 3 by ring]
  linarith

/-- Explicit named-endpoint version of `l1_negPos_chain_i` for `n ≥ 18` (`n ≡ 2 (mod 8)`). -/
theorem l1_negPos_named_i {n : ℕ} (hn18 : 18 ≤ n) (hn8 : n % 8 = 2) :
    ((stepFourUp 4 ((n - 2) / 2) ++ (n - 6) / 2 :: stepFourDown ((n - 14) / 2) 2).map
      fun r ↦ negCycleEnergy r + posCycleEnergy (n - r)).IsChain (· > ·) := by
  have h := l1_negPos_chain_i (by omega : 5 < n) (by omega) (by omega)
  rw [stepFourDown_concat (by omega : 2 + 4 ≤ n / 2 - 3) (by omega),
    show n / 2 - 3 - 4 = (n - 14) / 2 by omega] at h
  simpa only [show n / 2 - 1 = (n - 2) / 2 by omega, show n / 2 - 3 = (n - 6) / 2 by omega] using h

/-- Strictly decreasing positive-negative even-cycle diagonal chain when `5 < n`, `n ≡ 2 (mod 4)`,
and `(n / 2 - 3) ≡ 0 (mod 4)`. -/
theorem l1_posNeg_chain_ii {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) (hmid : (n / 2 - 3) % 4 = 0) :
    ((stepFourUp 2 (n / 2 - 1) ++
      (if 14 ≤ n then stepFourDown (n / 2 - 3) 4 else [])).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have h1 := l1_posNeg_csc hn5 hn4 (a := 2) (b := n / 2 - 1) (by decide) (by omega)
  split_ifs with hn14
  · refine half_append_gt (by omega) (by omega) (by omega) (by omega) h1
      (l1_posNeg_cot hn5 hn4 (by decide) (by omega) (by decide)) ?_
    rw [posCycleEnergy_eq_csc_real (by omega : (n / 2 - 1) % 4 = 2),
      negCycleEnergy_eq_csc_real (by omega : (n - (n / 2 - 1)) % 4 = 0),
      posCycleEnergy_eq_cot_real hmid,
      negCycleEnergy_eq_cot_real (by omega : (n - (n / 2 - 3)) % 4 = 2),
      Nat.cast_sub (by omega : n / 2 - 3 ≤ n), Nat.cast_sub (by omega : n / 2 - 1 ≤ n),
      cast_half_sub (by omega) (by omega : 3 ≤ n / 2),
      cast_half_sub (by omega) (by omega : 1 ≤ n / 2)]
    have hm := cot_mid_lt_csc_mid_shift (show (10 : ℝ) ≤ n by exact_mod_cast (by omega : 10 ≤ n))
    push_cast at hm ⊢
    rw [show (n : ℝ) - ((n : ℝ) / 2 - 1) = (n : ℝ) / 2 + 1 by ring,
      show (n : ℝ) - ((n : ℝ) / 2 - 3) = (n : ℝ) / 2 + 3 by ring]
    linarith
  · simpa using h1

/-- Explicit named-endpoint version of `l1_posNeg_chain_ii` for `n ≥ 22` (`n ≡ 6 (mod 8)`). -/
theorem l1_posNeg_named_ii {n : ℕ} (hn22 : 22 ≤ n) (hn8 : n % 8 = 6) :
    ((stepFourUp 2 ((n - 2) / 2) ++ (n - 6) / 2 :: stepFourDown ((n - 14) / 2) 4).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have h := l1_posNeg_chain_ii (by omega : 5 < n) (by omega) (by omega)
  simp only [show 14 ≤ n by omega, ↓reduceIte] at h
  rw [stepFourDown_concat (by omega : 4 + 4 ≤ n / 2 - 3) (by omega),
    show n / 2 - 3 - 4 = (n - 14) / 2 by omega] at h
  simpa only [show n / 2 - 3 = (n - 6) / 2 by omega, show n / 2 - 1 = (n - 2) / 2 by omega] using h

/-- Strictly decreasing negative-positive even-cycle diagonal chain when `5 < n`, `n ≡ 2 (mod 4)`,
and `(n / 2 - 3) ≡ 0 (mod 4)`. -/
theorem l1_negPos_chain_ii {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) (hmid : (n / 2 - 3) % 4 = 0) :
    (((if 14 ≤ n then stepFourUp 4 (n / 2 - 3) else []) ++ stepFourDown (n / 2 - 1) 2).map
      fun r ↦ negCycleEnergy r + posCycleEnergy (n - r)).IsChain (· > ·) := by
  have h2 := l1_negPos_cot hn5 hn4 (a := n / 2 - 1) (b := 2) (by decide) (by omega)
  split_ifs with hn14
  · refine half_append_gt (by omega) (by omega) (by omega) (by omega)
      (l1_negPos_csc hn5 hn4 (by decide) (by omega) (by decide)) h2 ?_
    rw [negCycleEnergy_eq_csc_real hmid,
      posCycleEnergy_eq_csc_real (by omega : (n - (n / 2 - 3)) % 4 = 2),
      negCycleEnergy_eq_cot_real (by omega : (n / 2 - 1) % 4 = 2),
      posCycleEnergy_eq_cot_real (by omega : (n - (n / 2 - 1)) % 4 = 0),
      Nat.cast_sub (by omega : n / 2 - 3 ≤ n), Nat.cast_sub (by omega : n / 2 - 1 ≤ n)]
    have hj := half_cot_lt_csc_jump hn5 (by omega : 2 ≤ n / 2 - 3) (by omega : 2 ≤ n / 2 - 1)
      (by omega) (by omega)
    linarith
  · simpa using h2

/-- Explicit named-endpoint version of `l1_negPos_chain_ii` for `n ≥ 14` (`n ≡ 6 (mod 8)`). -/
theorem l1_negPos_named_ii {n : ℕ} (hn14 : 14 ≤ n) (hn8 : n % 8 = 6) :
    ((stepFourUp 4 ((n - 6) / 2) ++ (n - 2) / 2 :: stepFourDown ((n - 10) / 2) 2).map
      fun r ↦ negCycleEnergy r + posCycleEnergy (n - r)).IsChain (· > ·) := by
  have h := l1_negPos_chain_ii (by omega : 5 < n) (by omega) (by omega)
  simp only [hn14, ↓reduceIte] at h
  rw [stepFourDown_concat (by omega : 2 + 4 ≤ n / 2 - 1) (by omega),
    show n / 2 - 1 - 4 = (n - 10) / 2 by omega] at h
  simpa only [show n / 2 - 3 = (n - 6) / 2 by omega, show n / 2 - 1 = (n - 2) / 2 by omega] using h

/-- Global maximum of `posCycleEnergy r + negCycleEnergy (n - r)` on even `r ∈ [2, n - 2]` when
`5 < n` and `n ≡ 2 (mod 4)` is attained at `r = 2`. -/
theorem l1_posNeg_max {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) :
    posCycleEnergy r + negCycleEnergy (n - r) ≤ posCycleEnergy 2 + negCycleEnergy (n - 2) := by
  let k := min r (n - r)
  have hk_sym := pair_sym_min (by omega : r ≤ n) (fun x ↦ 1 / Real.sin (π / (x : ℝ)))
  rw [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : k ≤ n)] at hk_sym
  have hlem := lem3_sym_le (by omega : 4 < n) (by omega : 2 ≤ 2) (by omega : 2 ≤ k) (by omega)
  rw [← hk_sym] at hlem
  rw [posCycleEnergy_eq_csc_real (by decide : (2 : ℕ) % 4 = 2),
    negCycleEnergy_eq_csc_real (by omega : (n - 2) % 4 = 0), Nat.cast_sub (by omega : 2 ≤ n)]
  rcases show r % 4 = 2 ∨ r % 4 = 0 by omega with hr2m | hr0
  · rw [posCycleEnergy_eq_csc_real hr2m, negCycleEnergy_eq_csc_real (by omega : (n - r) % 4 = 0),
      Nat.cast_sub (by omega : r ≤ n)]
    push_cast at hlem ⊢; linarith
  · rw [posCycleEnergy_eq_cot_real hr0, negCycleEnergy_eq_cot_real (by omega : (n - r) % 4 = 2),
      Nat.cast_sub (by omega : r ≤ n)]
    have hc1 := cot_lt_inv_sin_of_ge_two (show (2 : ℝ) ≤ r by exact_mod_cast hr2)
    have hc2 := cot_lt_inv_sin_of_ge_two (z := (n : ℝ) - r)
      (by linarith [show (r + 2 : ℝ) ≤ n by exact_mod_cast (by omega : r + 2 ≤ n)])
    push_cast at hlem ⊢; linarith

/-- Global maximum of `negCycleEnergy r + posCycleEnergy (n - r)` on even `r ∈ [2, n - 2]` when
`5 < n` and `n ≡ 2 (mod 4)` is attained at `r = n - 2` (rather than `r = 4`). -/
theorem l1_negPos_max_repaired {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) :
    negCycleEnergy r + posCycleEnergy (n - r) ≤ negCycleEnergy (n - 2) + posCycleEnergy 2 := by
  have h := l1_posNeg_max hn5 hn4 (r := n - r) (by omega) (by omega) (by omega)
  rw [show n - (n - r) = r by omega] at h; linarith

/-- Half-interval maximum of `negCycleEnergy r + posCycleEnergy (n - r)` on even `r ∈ [2, n / 2]`
when `5 < n` and `n ≡ 2 (mod 4)` is attained at `r = 4`. -/
theorem l1_negPos_half_max {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hr_half : r ≤ n / 2) :
    negCycleEnergy r + posCycleEnergy (n - r) ≤ negCycleEnergy 4 + posCycleEnergy (n - 4) := by
  rcases show n = 6 ∨ 10 ≤ n by omega with rfl | hn10
  · rcases show r = 2 by omega with rfl
    rw [show 6 - 2 = 4 by decide, show 6 - 4 = 2 by decide]
    simp only [negCycleEnergy_two, posCycleEnergy_four, negCycleEnergy_four, posCycleEnergy_two]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  · rcases show (n / 2 - 3) % 4 = 2 ∨ (n / 2 - 3) % 4 = 0 by omega with hm2 | hm0
    · exact half_max_of_append (by omega : 4 ≤ n / 2 - 1) (l1_negPos_chain_i hn5 hn4 hm2)
        (by rcases show r % 4 = 0 ∨ r % 4 = 2 by omega with h0 | h2
            · exact .inl (mem_stepFourUp.mpr ⟨by omega, by omega, by omega⟩)
            · exact .inr (mem_stepFourDown.mpr ⟨hr2, by omega, by omega⟩))
    · have hch := l1_negPos_chain_ii hn5 hn4 hm0
      simp only [show 14 ≤ n by omega, ↓reduceIte] at hch
      exact half_max_of_append (by omega : 4 ≤ n / 2 - 3) hch
        (by rcases show r % 4 = 0 ∨ r % 4 = 2 by omega with h0 | h2
            · exact .inl (mem_stepFourUp.mpr ⟨by omega, by omega, by omega⟩)
            · exact .inr (mem_stepFourDown.mpr ⟨hr2, by omega, by omega⟩))

/-- Counterexample (`n = 10`) showing `r = 4` is not the global maximum of
`negCycleEnergy r + posCycleEnergy (n - r)` on `[2, n - 2]`. -/
theorem l1_counterexample :
    negCycleEnergy 4 + posCycleEnergy (10 - 4) < negCycleEnergy (10 - 2) + posCycleEnergy 2 := by
  have h := csc_four_add_csc_lt_two_add_csc (n := 10) (by norm_num)
  rw [negCycleEnergy_eq_csc_real (by decide : (4 : ℕ) % 4 = 0),
    posCycleEnergy_eq_csc_real (by decide : (10 - 4) % 4 = 2),
    negCycleEnergy_eq_csc_real (by decide : (10 - 2) % 4 = 0),
    posCycleEnergy_eq_csc_real (by decide : (2 : ℕ) % 4 = 2)]
  push_cast at h ⊢; linarith

/-- For `5 < n` and `n ≡ 0 (mod 4)`, `posCycleEnergy r + negCycleEnergy (n - r)` strictly
decreases along `[n - 4, n - 8, ..., 4]`. -/
theorem l2_part1 {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) :
    ((stepFourDown (n - 4) 4).map fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain
      (· > ·) :=
  chain_step_four_strictMonoOn (f := fun z : ℝ ↦ 2 * (Real.cot (π / z) +
    1 / Real.sin (π / ((n : ℝ) - z)))) (s := Set.Icc 2 ((n : ℝ) - 2))
    (fun x hx4 hxn _ ↦ ⟨by exact_mod_cast (by omega : 2 ≤ x),
      by linarith [show (x + 2 : ℝ) ≤ n by exact_mod_cast (by omega : x + 2 ≤ n)]⟩)
    (fun x hx4 hxn hmod ↦ by
      rw [posCycleEnergy_eq_cot_real (by omega), negCycleEnergy_eq_csc_real (by omega),
        Nat.cast_sub (by omega : x ≤ n)]; ring)
    lem6

/-- For `5 < n` and `n ≡ 0 (mod 4)`, `posCycleEnergy r + negCycleEnergy (n - r)` strictly
decreases along `[2, 6, ..., n - 2]`. -/
theorem l2_part2 {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) :
    ((stepFourUp 2 (n - 2)).map fun r ↦ posCycleEnergy r + negCycleEnergy (n - r)).IsChain
      (· > ·) :=
  chain_step_four_strictAntiOn (f := fun z : ℝ ↦ 2 * (1 / Real.sin (π / z) +
    Real.cot (π / ((n : ℝ) - z)))) (s := Set.Icc 2 ((n : ℝ) - 2))
    (fun x hx2 hxn _ ↦ ⟨by exact_mod_cast hx2,
      by linarith [show (x + 2 : ℝ) ≤ n by exact_mod_cast (by omega : x + 2 ≤ n)]⟩)
    (fun x hx2 hxn hmod ↦ by
      rw [posCycleEnergy_eq_csc_real (by omega), negCycleEnergy_eq_cot_real (by omega),
        Nat.cast_sub (by omega : x ≤ n)]; ring)
    lem2

/-- Repaired maximum when `5 < n`, `n ≡ 0 (mod 4)`, and `r ≡ 0 (mod 4)` in `[4, n - 4]`: attained
at `r = n - 4`. -/
theorem l2_part1_max_repaired {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0)
    (hr0 : r % 4 = 0) (hr4 : 4 ≤ r) (hrn : r ≤ n - 4) :
    posCycleEnergy r + negCycleEnergy (n - r) ≤ posCycleEnergy (n - 4) + negCycleEnergy 4 := by
  have hhead : ((stepFourDown (n - 4) 4).map
      fun x ↦ posCycleEnergy x + negCycleEnergy (n - x)).head? =
      some (posCycleEnergy (n - 4) + negCycleEnergy 4) := by
    rw [List.head?_map, stepFourDown_head? (by omega : 4 ≤ n - 4) (by omega)]
    simp [show n - (n - 4) = 4 by omega]
  exact chain_head_ge_of_gt (l2_part1 hn5 hn4) hhead _ (List.mem_map.mpr
    ⟨r, mem_stepFourDown.mpr ⟨hr4, hrn, by omega⟩, rfl⟩)

/-- Maximum when `5 < n`, `n ≡ 0 (mod 4)`, and `r ≡ 2 (mod 4)` in `[2, n - 2]`: attained at
`r = 2`. -/
theorem l2_part2_max {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0)
    (hr2m : r % 4 = 2) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) :
    posCycleEnergy r + negCycleEnergy (n - r) ≤ posCycleEnergy 2 + negCycleEnergy (n - 2) := by
  have hhead : ((stepFourUp 2 (n - 2)).map
      fun x ↦ posCycleEnergy x + negCycleEnergy (n - x)).head? =
      some (posCycleEnergy 2 + negCycleEnergy (n - 2)) := by
    rw [List.head?_map, stepFourUp_head? (by omega : 2 ≤ n - 2)]; rfl
  exact chain_head_ge_of_gt (l2_part2 hn5 hn4) hhead _ (List.mem_map.mpr
    ⟨r, mem_stepFourUp.mpr ⟨hr2, hrn, by omega⟩, rfl⟩)

/-- Counterexample (`n = 12`) showing `r = 4` is strictly smaller than `r = 8` for
`posCycleEnergy r + negCycleEnergy (n - r)` with `n ≡ 0 (mod 4)` and `r ≡ 0 (mod 4)`. -/
theorem l2_prose_counterexample :
    posCycleEnergy 4 + negCycleEnergy (12 - 4) < posCycleEnergy 8 + negCycleEnergy (12 - 8) := by
  have h := lem6 (n := (12 : ℝ)) (show (4 : ℝ) ∈ Set.Icc 2 (12 - 2) by norm_num)
    (show (8 : ℝ) ∈ Set.Icc 2 (12 - 2) by norm_num) (by norm_num)
  rw [posCycleEnergy_eq_cot_real (by decide : (4 : ℕ) % 4 = 0),
    negCycleEnergy_eq_csc_real (by decide : (12 - 4) % 4 = 0),
    posCycleEnergy_eq_cot_real (by decide : (8 : ℕ) % 4 = 0),
    negCycleEnergy_eq_csc_real (by decide : (12 - 8) % 4 = 0)]
  push_cast at h ⊢; linarith

/-- Shifted chain for `5 < n`, `n ≡ 1 (mod 4)`, `r ≡ 0 (mod 4)`: strictly decreasing along
`[n - 5, n - 9, ..., 4]`. -/
theorem l3_part1 {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) :
    ((stepFourDown (n - 5) 4).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show n - 1 - 4 = n - 5 by omega, show ∀ r, n - 1 - r = n - r - 1 by omega] using
    l2_part1 (n := n - 1) (by omega) (by omega)

/-- Shifted chain for `5 < n`, `n ≡ 1 (mod 4)`, `r ≡ 2 (mod 4)`: strictly decreasing along
`[2, 6, ..., n - 3]`. -/
theorem l3_part2 {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) :
    ((stepFourUp 2 (n - 3)).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show n - 1 - 2 = n - 3 by omega, show ∀ r, n - 1 - r = n - r - 1 by omega] using
    l2_part2 (n := n - 1) (by omega) (by omega)

/-- Repaired maximum for `5 < n`, `n ≡ 1 (mod 4)`, `r ≡ 0 (mod 4)` in `[4, n - 5]`: attained at
`r = n - 5`. -/
theorem l3_part1_max_repaired {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1)
    (hr0 : r % 4 = 0) (hr4 : 4 ≤ r) (hrn : r ≤ n - 5) :
    posCycleEnergy r + negCycleEnergy (n - r - 1) ≤ posCycleEnergy (n - 5) + negCycleEnergy 4 := by
  simpa only [show n - 1 - r = n - r - 1 by omega, show n - 1 - 4 = n - 5 by omega] using
    l2_part1_max_repaired (n := n - 1) (r := r) (by omega) (by omega) hr0 hr4 (by omega)

/-- Maximum for `5 < n`, `n ≡ 1 (mod 4)`, `r ≡ 2 (mod 4)` in `[2, n - 3]`: attained at `r = 2`. -/
theorem l3_part2_max {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1)
    (hr2m : r % 4 = 2) (hr2 : 2 ≤ r) (hrn : r ≤ n - 3) :
    posCycleEnergy r + negCycleEnergy (n - r - 1) ≤ posCycleEnergy 2 + negCycleEnergy (n - 3) := by
  simpa only [show n - 1 - r = n - r - 1 by omega, show n - 1 - 2 = n - 3 by omega] using
    l2_part2_max (n := n - 1) (r := r) (by omega) (by omega) hr2m hr2 (by omega)

/-- Counterexample (`n = 13`) showing `r = 4` is strictly smaller than `r = 8` for
`posCycleEnergy r + negCycleEnergy (n - r - 1)` with `n ≡ 1 (mod 4)` and `r ≡ 0 (mod 4)`. -/
theorem l3_prose_counterexample :
    posCycleEnergy 4 + negCycleEnergy (13 - 4 - 1) <
      posCycleEnergy 8 + negCycleEnergy (13 - 8 - 1) := l2_prose_counterexample

/-- Shifted positive-negative even-cycle chain when `5 < n`, `n ≡ 3 (mod 4)`, and
`((n - 1) / 2 - 3) ≡ 2 (mod 4)`. -/
theorem l4_posNeg_chain_i {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3)
    (hmid : ((n - 1) / 2 - 3) % 4 = 2) :
    ((stepFourUp 2 ((n - 1) / 2 - 3) ++ stepFourDown ((n - 1) / 2 - 1) 4).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show ∀ r, n - 1 - r = n - r - 1 by omega] using
    l1_posNeg_chain_i (n := n - 1) (by omega) (by omega) hmid

/-- Shifted negative-positive even-cycle chain when `5 < n`, `n ≡ 3 (mod 4)`, and
`((n - 1) / 2 - 3) ≡ 2 (mod 4)`. -/
theorem l4_negPos_chain_i {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3)
    (hmid : ((n - 1) / 2 - 3) % 4 = 2) :
    ((stepFourUp 4 ((n - 1) / 2 - 1) ++ stepFourDown ((n - 1) / 2 - 3) 2).map
      fun r ↦ negCycleEnergy r + posCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show ∀ r, n - 1 - r = n - r - 1 by omega] using
    l1_negPos_chain_i (n := n - 1) (by omega) (by omega) hmid

/-- Shifted positive-negative even-cycle chain when `5 < n`, `n ≡ 3 (mod 4)`, and
`((n - 1) / 2 - 3) ≡ 0 (mod 4)`. -/
theorem l4_posNeg_chain_ii {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3)
    (hmid : ((n - 1) / 2 - 3) % 4 = 0) :
    ((stepFourUp 2 ((n - 1) / 2 - 1) ++
      (if 14 ≤ n - 1 then stepFourDown ((n - 1) / 2 - 3) 4 else [])).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show ∀ r, n - 1 - r = n - r - 1 by omega] using
    l1_posNeg_chain_ii (n := n - 1) (by omega) (by omega) hmid

/-- Shifted negative-positive even-cycle chain when `5 < n`, `n ≡ 3 (mod 4)`, and
`((n - 1) / 2 - 3) ≡ 0 (mod 4)`. -/
theorem l4_negPos_chain_ii {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3)
    (hmid : ((n - 1) / 2 - 3) % 4 = 0) :
    (((if 14 ≤ n - 1 then stepFourUp 4 ((n - 1) / 2 - 3) else []) ++
      stepFourDown ((n - 1) / 2 - 1) 2).map
      fun r ↦ negCycleEnergy r + posCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show ∀ r, n - 1 - r = n - r - 1 by omega] using
    l1_negPos_chain_ii (n := n - 1) (by omega) (by omega) hmid

/-- Global maximum of `posCycleEnergy r + negCycleEnergy (n - r - 1)` on even `r ∈ [2, n - 3]`
when `5 < n` and `n ≡ 3 (mod 4)` is attained at `r = 2`. -/
theorem l4_posNeg_max {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 3) :
    posCycleEnergy r + negCycleEnergy (n - r - 1) ≤ posCycleEnergy 2 + negCycleEnergy (n - 3) := by
  simpa only [show n - 1 - r = n - r - 1 by omega, show n - 1 - 2 = n - 3 by omega] using
    l1_posNeg_max (n := n - 1) (r := r) (by omega) (by omega) hr_even hr2 (by omega)

/-- Global maximum of `negCycleEnergy r + posCycleEnergy (n - r - 1)` on even `r ∈ [2, n - 3]`
when `5 < n` and `n ≡ 3 (mod 4)` is attained at `r = n - 3` (rather than `r = 4`). -/
theorem l4_negPos_max_repaired {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 3) :
    negCycleEnergy r + posCycleEnergy (n - r - 1) ≤
      negCycleEnergy (n - 3) + posCycleEnergy 2 := by
  simpa only [show n - 1 - r = n - r - 1 by omega, show n - 1 - 2 = n - 3 by omega] using
    l1_negPos_max_repaired (n := n - 1) (r := r) (by omega) (by omega) hr_even hr2 (by omega)

/-- Counterexample (`n = 11`) showing `r = 4` is not the global maximum of
`negCycleEnergy r + posCycleEnergy (n - r - 1)` on `[2, n - 3]`. -/
theorem l4_counterexample :
    negCycleEnergy 4 + posCycleEnergy (11 - 4 - 1) <
      negCycleEnergy (11 - 3) + posCycleEnergy 2 := l1_counterexample

/-- Repaired mixed-sign even-cycle extremal inequalities across all `n mod 4`, with global maxima
at `r = n - 2` (for `n ≡ 2 mod 4`) and `r = n - 3` (for `n ≡ 3 mod 4`) in the `[r⁻, ·]` case. -/
theorem cor2_repaired {n r : ℕ} (hn5 : 5 < n) (hr_even : r % 2 = 0)
    (hr2 : 2 ≤ r) (hnr : 2 ≤ n - r) :
    (n % 4 = 0 →
      (r % 4 = 0 → negCycleEnergy r + posCycleEnergy (n - r) ≤
        negCycleEnergy 4 + posCycleEnergy (n - 4)) ∧
      (r % 4 = 2 → negCycleEnergy r + posCycleEnergy (n - r) ≤
        negCycleEnergy (n - 2) + posCycleEnergy 2)) ∧
    (n % 4 = 2 →
      posCycleEnergy r + negCycleEnergy (n - r) ≤ posCycleEnergy 2 + negCycleEnergy (n - 2) ∧
      negCycleEnergy r + posCycleEnergy (n - r) ≤ negCycleEnergy (n - 2) + posCycleEnergy 2) ∧
    (n % 4 = 3 →
      posCycleEnergy r + negCycleEnergy (n - r - 1) ≤ posCycleEnergy 2 + negCycleEnergy (n - 3) ∧
      negCycleEnergy r + posCycleEnergy (n - r - 1) ≤ negCycleEnergy (n - 3) + posCycleEnergy 2) ∧
    (n % 4 = 1 →
      (r % 4 = 0 → negCycleEnergy r + posCycleEnergy (n - r - 1) ≤
        negCycleEnergy 4 + posCycleEnergy (n - 5)) ∧
      (r % 4 = 2 → negCycleEnergy r + posCycleEnergy (n - r - 1) ≤
        negCycleEnergy (n - 3) + posCycleEnergy 2)) := by
  refine ⟨fun hn0 ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
    fun hn2 ↦ ⟨l1_posNeg_max hn5 hn2 hr_even hr2 (by omega),
      l1_negPos_max_repaired hn5 hn2 hr_even hr2 (by omega)⟩,
    fun hn3 ↦ ⟨l4_posNeg_max hn5 hn3 hr_even hr2 (by omega),
      l4_negPos_max_repaired hn5 hn3 hr_even hr2 (by omega)⟩, fun hn1 ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · have h := l2_part1_max_repaired hn5 hn0 (r := n - r) (by omega) (by omega) (by omega)
    rw [show n - (n - r) = r by omega] at h; linarith
  · have h := l2_part2_max hn5 hn0 (r := n - r) (by omega) hnr (by omega)
    rw [show n - (n - r) = r by omega] at h; linarith
  · have h := l3_part1_max_repaired hn5 hn1 (r := n - r - 1) (by omega) (by omega) (by omega)
    rw [show n - (n - r - 1) - 1 = r by omega] at h; linarith
  · have h := l3_part2_max hn5 hn1 (r := n - r - 1) (by omega) (by omega) (by omega)
    rw [show n - (n - r - 1) - 1 = r by omega] at h; linarith

/-- Counterexample (`n = 10`) showing `r = 4` does not maximize
`negCycleEnergy r + posCycleEnergy (10 - r)` over all even `r ∈ [2, 8]`. -/
theorem cor2_ii_counterexample :
    negCycleEnergy 4 + posCycleEnergy (10 - 4) < negCycleEnergy 8 + posCycleEnergy (10 - 8) :=
  l1_counterexample

/-- Counterexample (`n = 11`) showing `r = 4` does not maximize
`negCycleEnergy r + posCycleEnergy (11 - r - 1)` over all even `r ∈ [2, 8]`. -/
theorem cor2_iii_counterexample :
    negCycleEnergy 4 + posCycleEnergy (11 - 4 - 1) <
      negCycleEnergy 8 + posCycleEnergy (11 - 8 - 1) := l4_counterexample

/-! ### Negative-Negative Even Cycle Ordering (`lem12`–`lem15`, `cor3_repaired`) -/

private lemma negNeg_csc {n a b : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0)
    (ha : a % 4 = 0) (hb : b ≤ n / 2) (ha4 : 4 ≤ a) :
    ((stepFourUp a b).map fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) :=
  half_csc_chain hn5 hb _ fun x hax hxb hmod ↦ ⟨by omega, by
    rw [negCycleEnergy_eq_csc_real (by omega), negCycleEnergy_eq_csc_real (by omega),
      Nat.cast_sub (by omega : x ≤ n)]; ring⟩

private lemma negNeg_cot {n a b : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0)
    (hb : b % 4 = 2) (ha : a ≤ n / 2) :
    ((stepFourDown a b).map fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) :=
  half_cot_chain hn5 ha _ fun x hbx hxa hmod ↦ ⟨by omega, by
    rw [negCycleEnergy_eq_cot_real (by omega), negCycleEnergy_eq_cot_real (by omega),
      Nat.cast_sub (by omega : x ≤ n)]; ring⟩

/-- Strictly decreasing negative-negative even-cycle diagonal chain when `5 < n`, `n ≡ 0 (mod 4)`,
and `n / 2 ≡ 0 (mod 4)` (`n % 8 = 0`). -/
theorem lem12_chain_i {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) (hmid : (n / 2) % 4 = 0) :
    ((stepFourUp 4 (n / 2) ++ stepFourDown (n / 2 - 2) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have hn8 : 8 ≤ n := by omega
  refine half_append_gt (by omega) (by omega) (by omega) (by omega)
    (negNeg_csc hn5 hn4 (by decide) (by omega) (by decide))
    (negNeg_cot hn5 hn4 (by decide) (by omega)) ?_
  rw [negCycleEnergy_eq_csc_real hmid, negCycleEnergy_eq_csc_real (by omega : (n - n / 2) % 4 = 0),
    negCycleEnergy_eq_cot_real (by omega : (n / 2 - 2) % 4 = 2),
    negCycleEnergy_eq_cot_real (by omega : (n - (n / 2 - 2)) % 4 = 2),
    Nat.cast_sub (by omega : n / 2 - 2 ≤ n), Nat.cast_sub (by omega : n / 2 ≤ n),
    cast_half_sub (by omega) (by omega : 2 ≤ n / 2), cast_half_eq (by omega)]
  have hm := cot_mid_lt_csc_mid_two (show (8 : ℝ) ≤ n by exact_mod_cast hn8)
  have hfour : 4 / Real.sin (π / ((n : ℝ) / 2)) =
      2 * (1 / Real.sin (π / ((n : ℝ) / 2))) + 2 * (1 / Real.sin (π / ((n : ℝ) / 2))) := by ring
  push_cast at hm ⊢
  rw [show (n : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 by ring,
    show (n : ℝ) - ((n : ℝ) / 2 - 2) = (n : ℝ) / 2 + 2 by ring]
  linarith

/-- Explicit named-endpoint version of `lem12_chain_i` for `n ≥ 16` (`n ≡ 0 (mod 8)`). -/
theorem lem12_named_i {n : ℕ} (hn16 : 16 ≤ n) (hn8 : n % 8 = 0) :
    ((stepFourUp 4 (n / 2) ++ (n - 4) / 2 :: stepFourDown ((n - 12) / 2) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have h := lem12_chain_i (by omega : 5 < n) (by omega) (by omega)
  rw [stepFourDown_concat (by omega : 2 + 4 ≤ n / 2 - 2) (by omega),
    show n / 2 - 2 - 4 = (n - 12) / 2 by omega] at h
  simpa only [show n / 2 - 2 = (n - 4) / 2 by omega] using h

/-- Strictly decreasing negative-negative even-cycle diagonal chain when `5 < n`, `n ≡ 0 (mod 4)`,
and `n / 2 ≡ 2 (mod 4)` (`n % 8 = 4`, `12 ≤ n`). -/
theorem lem12_chain_ii {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) (hmid : (n / 2) % 4 = 2) :
    ((stepFourUp 4 (n / 2 - 2) ++ stepFourDown (n / 2) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have hn12 : 12 ≤ n := by omega
  refine half_append_gt (by omega) (by omega) (by omega) (by omega)
    (negNeg_csc hn5 hn4 (by decide) (by omega) (by decide))
    (negNeg_cot hn5 hn4 (by decide) (by omega)) ?_
  rw [negCycleEnergy_eq_csc_real (by omega : (n / 2 - 2) % 4 = 0),
    negCycleEnergy_eq_csc_real (by omega : (n - (n / 2 - 2)) % 4 = 0),
    negCycleEnergy_eq_cot_real hmid, negCycleEnergy_eq_cot_real (by omega : (n - n / 2) % 4 = 2),
    Nat.cast_sub (by omega : n / 2 ≤ n), Nat.cast_sub (by omega : n / 2 - 2 ≤ n)]
  have hj := half_cot_lt_csc_jump hn5 (by omega : 2 ≤ n / 2 - 2) (by omega : 2 ≤ n / 2)
    (by omega) (by omega)
  linarith

/-- Explicit named-endpoint version of `lem12_chain_ii` for `n ≥ 20` (`n ≡ 4 (mod 8)`). -/
theorem lem12_named_ii {n : ℕ} (hn20 : 20 ≤ n) (hn8 : n % 8 = 4) :
    ((stepFourUp 4 ((n - 4) / 2) ++ (n / 2) :: stepFourDown ((n - 8) / 2) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) := by
  have h := lem12_chain_ii (by omega : 5 < n) (by omega) (by omega)
  rw [stepFourDown_concat (by omega : 2 + 4 ≤ n / 2) (by omega),
    show n / 2 - 4 = (n - 8) / 2 by omega] at h
  simpa only [show n / 2 - 2 = (n - 4) / 2 by omega] using h

/-- Global maximum of `negCycleEnergy r + negCycleEnergy (n - r)` for `5 < n` and `n ≡ 0 (mod 4)`
is attained at `r = 4`. -/
theorem lem12_max {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) :
    negCycleEnergy r + negCycleEnergy (n - r) ≤ negCycleEnergy 4 + negCycleEnergy (n - 4) := by
  let k := min r (n - r)
  rw [pair_sym_min (by omega : r ≤ n) negCycleEnergy]
  rcases show (n / 2) % 4 = 0 ∨ (n / 2) % 4 = 2 by omega with hm0 | hm2
  · exact half_max_of_append (by omega : 4 ≤ n / 2) (lem12_chain_i hn5 hn4 hm0)
      (by rcases show k % 4 = 0 ∨ k % 4 = 2 by omega with h0 | h2
          · exact .inl (mem_stepFourUp.mpr ⟨by omega, by omega, by omega⟩)
          · exact .inr (mem_stepFourDown.mpr ⟨by omega, by omega, by omega⟩))
  · exact half_max_of_append (by omega : 4 ≤ n / 2 - 2) (lem12_chain_ii hn5 hn4 hm2)
      (by rcases show k % 4 = 0 ∨ k % 4 = 2 by omega with h0 | h2
          · exact .inl (mem_stepFourUp.mpr ⟨by omega, by omega, by omega⟩)
          · exact .inr (mem_stepFourDown.mpr ⟨by omega, by omega, by omega⟩))

/-- Repaired negative-negative even-cycle ordering when `5 < n` and `n ≡ 2 (mod 4)`:
`negCycleEnergy r + negCycleEnergy (n - r)` decreases along `[n - 4, ..., 2]` and is maximized at
`r = 4` (equivalently `r = n - 4`). -/
theorem lem13_repaired {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) :
    ((stepFourDown (n - 4) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) ∧
    (∀ r, r % 2 = 0 → 2 ≤ r → r ≤ n - 2 →
      negCycleEnergy r + negCycleEnergy (n - r) ≤ negCycleEnergy 4 + negCycleEnergy (n - 4)) := by
  have hch : ((stepFourDown (n - 4) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r)).IsChain (· > ·) :=
    chain_step_four_strictMonoOn (f := fun z : ℝ ↦ 2 * (Real.cot (π / z) +
      1 / Real.sin (π / ((n : ℝ) - z)))) (s := Set.Icc 2 ((n : ℝ) - 2))
      (fun x hx2 hxn _ ↦ ⟨by exact_mod_cast hx2,
        by linarith [show (x + 2 : ℝ) ≤ n by exact_mod_cast (by omega : x + 2 ≤ n)]⟩)
      (fun x hx2 hxn hmod ↦ by
        rw [negCycleEnergy_eq_cot_real (by omega),
          negCycleEnergy_eq_csc_real (by omega), Nat.cast_sub (by omega : x ≤ n)]; ring)
      lem6
  refine ⟨hch, fun r hr_even hr2 hrn ↦ ?_⟩
  have hhead : ((stepFourDown (n - 4) 2).map
      fun x ↦ negCycleEnergy x + negCycleEnergy (n - x)).head? =
      some (negCycleEnergy (n - 4) + negCycleEnergy 4) := by
    rw [List.head?_map, stepFourDown_head? (by omega : 2 ≤ n - 4) (by omega)]
    simp [show n - (n - 4) = 4 by omega]
  have hmem : ∀ x, x % 4 = 2 → 2 ≤ x → x ≤ n - 4 →
      negCycleEnergy x + negCycleEnergy (n - x) ≤ negCycleEnergy 4 + negCycleEnergy (n - 4) := by
    intro x hx2m hx2 hxn4
    have hle := chain_head_ge_of_gt hch hhead _ (List.mem_map.mpr
      ⟨x, mem_stepFourDown.mpr ⟨hx2, hxn4, by omega⟩, rfl⟩)
    linarith
  rcases show r % 4 = 2 ∨ r % 4 = 0 by omega with hr2m | hr0
  · exact hmem r hr2m hr2 (by omega)
  · have hle := hmem (n - r) (by omega) (by omega) (by omega)
    rw [show n - (n - r) = r by omega, add_comm] at hle; exact hle

/-- Counterexample (`n = 10`) showing `r = 2` is strictly smaller than `r = 6` and `r = 4` for
`negCycleEnergy r + negCycleEnergy (10 - r)`. -/
theorem lem13_counterexample :
    negCycleEnergy 2 + negCycleEnergy (10 - 2) < negCycleEnergy 6 + negCycleEnergy (10 - 6) ∧
    negCycleEnergy 2 + negCycleEnergy (10 - 2) < negCycleEnergy 4 + negCycleEnergy (10 - 4) := by
  have h := lem6 (n := (10 : ℝ)) (show (2 : ℝ) ∈ Set.Icc 2 (10 - 2) by norm_num)
    (show (6 : ℝ) ∈ Set.Icc 2 (10 - 2) by norm_num) (by norm_num)
  rw [negCycleEnergy_eq_cot_real (by decide : (2 : ℕ) % 4 = 2),
    negCycleEnergy_eq_csc_real (by decide : (10 - 2) % 4 = 0),
    negCycleEnergy_eq_cot_real (by decide : (6 : ℕ) % 4 = 2),
    negCycleEnergy_eq_csc_real (by decide : (10 - 6) % 4 = 0)]
  push_cast at h ⊢; exact ⟨by linarith, by linarith⟩

/-- Repaired negative-negative even-cycle ordering when `5 < n` and `n ≡ 3 (mod 4)` (`n - 1` shift
of `lem13_repaired`). -/
theorem lem14_repaired {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3) :
    ((stepFourDown (n - 5) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r - 1)).IsChain (· > ·) ∧
    (∀ r, r % 2 = 0 → 2 ≤ r → r ≤ n - 3 →
      negCycleEnergy r + negCycleEnergy (n - r - 1) ≤
        negCycleEnergy 4 + negCycleEnergy (n - 5)) := by
  simpa only [show n - 1 - 4 = n - 5 by omega, show n - 1 - 2 = n - 3 by omega,
    show ∀ r, n - 1 - r = n - r - 1 by omega] using
    lem13_repaired (n := n - 1) (by omega) (by omega)

/-- Counterexample (`n = 11`) showing `r = 2` is strictly smaller than `r = 6` and `r = 4` for
`negCycleEnergy r + negCycleEnergy (11 - r - 1)`. -/
theorem lem14_counterexample :
    negCycleEnergy 2 + negCycleEnergy (11 - 2 - 1) <
      negCycleEnergy 6 + negCycleEnergy (11 - 6 - 1) ∧
    negCycleEnergy 2 + negCycleEnergy (11 - 2 - 1) <
      negCycleEnergy 4 + negCycleEnergy (11 - 4 - 1) := lem13_counterexample

/-- Shifted negative-negative even-cycle chain when `5 < n`, `n ≡ 1 (mod 4)`, and
`((n - 1) / 2) ≡ 0 (mod 4)`. -/
theorem lem15_chain_i {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) (hmid : ((n - 1) / 2) % 4 = 0) :
    ((stepFourUp 4 ((n - 1) / 2) ++ stepFourDown ((n - 1) / 2 - 2) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show ∀ r, n - 1 - r = n - r - 1 by omega] using
    lem12_chain_i (n := n - 1) (by omega) (by omega) hmid

/-- Shifted negative-negative even-cycle chain when `5 < n`, `n ≡ 1 (mod 4)`, and
`((n - 1) / 2) ≡ 2 (mod 4)`. -/
theorem lem15_chain_ii {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) (hmid : ((n - 1) / 2) % 4 = 2) :
    ((stepFourUp 4 ((n - 1) / 2 - 2) ++ stepFourDown ((n - 1) / 2) 2).map
      fun r ↦ negCycleEnergy r + negCycleEnergy (n - r - 1)).IsChain (· > ·) := by
  simpa only [show ∀ r, n - 1 - r = n - r - 1 by omega] using
    lem12_chain_ii (n := n - 1) (by omega) (by omega) hmid

/-- Global maximum of `negCycleEnergy r + negCycleEnergy (n - r - 1)` for `5 < n` and
`n ≡ 1 (mod 4)` is attained at `r = 4`. -/
theorem lem15_max {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 3) :
    negCycleEnergy r + negCycleEnergy (n - r - 1) ≤
      negCycleEnergy 4 + negCycleEnergy (n - 5) := by
  simpa only [show n - 1 - r = n - r - 1 by omega, show n - 1 - 4 = n - 5 by omega] using
    lem12_max (n := n - 1) (r := r) (by omega) (by omega) hr_even hr2 (by omega)

/-- Repaired negative-negative even-cycle maxima across all `n % 4`: attained at `r = 4` in every
residue class for `5 < n`. -/
theorem cor3_repaired {n r : ℕ} (hn5 : 5 < n) (hr_even : r % 2 = 0)
    (hr2 : 2 ≤ r) (hnr : 2 ≤ n - r) :
    (n % 4 = 0 → negCycleEnergy r + negCycleEnergy (n - r) ≤
      negCycleEnergy 4 + negCycleEnergy (n - 4)) ∧
    (n % 4 = 2 → negCycleEnergy r + negCycleEnergy (n - r) ≤
      negCycleEnergy 4 + negCycleEnergy (n - 4)) ∧
    (n % 4 = 3 → negCycleEnergy r + negCycleEnergy (n - r - 1) ≤
      negCycleEnergy 4 + negCycleEnergy (n - 5)) ∧
    (n % 4 = 1 → negCycleEnergy r + negCycleEnergy (n - r - 1) ≤
      negCycleEnergy 4 + negCycleEnergy (n - 5)) :=
  ⟨fun hn0 ↦ lem12_max hn5 hn0 hr_even hr2 (by omega),
   fun hn2 ↦ (lem13_repaired hn5 hn2).2 r hr_even hr2 (by omega),
   fun hn3 ↦ (lem14_repaired hn5 hn3).2 r hr_even hr2 (by omega),
   fun hn1 ↦ lem15_max hn5 hn1 hr_even hr2 (by omega)⟩

/-- Counterexample (`n = 10`) showing `r = 2` is strictly smaller than `r = 4` for
`negCycleEnergy r + negCycleEnergy (10 - r)`. -/
theorem cor3_ii_counterexample :
    negCycleEnergy 2 + negCycleEnergy (10 - 2) < negCycleEnergy 4 + negCycleEnergy (10 - 4) :=
  lem13_counterexample.2

/-- Counterexample (`n = 11`) showing `r = 2` is strictly smaller than `r = 4` for
`negCycleEnergy r + negCycleEnergy (11 - r - 1)`. -/
theorem cor3_iii_counterexample :
    negCycleEnergy 2 + negCycleEnergy (11 - 2 - 1) <
      negCycleEnergy 4 + negCycleEnergy (11 - 4 - 1) := lem14_counterexample.2

/-! ### Extremal Bounds (`even_extremal_le`) -/

private lemma pos_neg_lt_two_add_pos_mod0 {n r : ℕ} (hn8 : 8 ≤ n) (hn0 : n % 4 = 0)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) :
    posCycleEnergy r + negCycleEnergy (n - r) < posCycleEnergy 2 + posCycleEnergy (n - 2) := by
  rcases show r % 4 = 0 ∨ r % 4 = 2 by omega with hr0 | hr2m
  · have h1 := l2_part1_max_repaired (by omega : 5 < n) hn0 hr0 (by omega) (by omega)
    have h2 := csc_four_add_cot_lt_two_add_csc (show (8 : ℝ) ≤ n by exact_mod_cast hn8)
    rw [posCycleEnergy_eq_cot_real (by omega : (n - 4) % 4 = 0),
      negCycleEnergy_eq_csc_real (by decide : (4 : ℕ) % 4 = 0),
      Nat.cast_sub (by omega : 4 ≤ n)] at h1
    rw [posCycleEnergy_eq_csc_real (by decide : (2 : ℕ) % 4 = 2),
      posCycleEnergy_eq_csc_real (by omega : (n - 2) % 4 = 2), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast at h2 ⊢; linarith
  · have h1 := l2_part2_max (by omega : 5 < n) hn0 hr2m hr2 hrn
    have hcot := cot_lt_inv_sin_of_ge_two
      (show (2 : ℝ) ≤ (n - 2 : ℕ) by exact_mod_cast (by omega : 2 ≤ n - 2))
    rw [negCycleEnergy_eq_cot_real (by omega : (n - 2) % 4 = 2)] at h1
    rw [posCycleEnergy_eq_csc_real (by omega : (n - 2) % 4 = 2)]; linarith

private lemma even_extremal_mod0 {n r : ℕ} (hn4 : 4 ≤ n) (hn0 : n % 4 = 0)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) (σ₁ σ₂ : ℤˣ) :
    pairEnergy r σ₁ (n - r) σ₂ ≤ posCycleEnergy 2 + posCycleEnergy (n - 2) := by
  rcases show n = 4 ∨ 8 ≤ n by omega with rfl | hn8
  · rcases show r = 2 by omega with rfl
    rcases Int.units_eq_one_or σ₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ₂ with rfl | rfl <;> simp
  · rcases Int.units_eq_one_or σ₁ with rfl | rfl <;> rcases Int.units_eq_one_or σ₂ with rfl | rfl
    · simp only [pairEnergy_pos_pos]; exact cor1_even_aux hn4 (by omega) hr2 hrn hr_even
    · simp only [pairEnergy_pos_neg]
      exact (pos_neg_lt_two_add_pos_mod0 hn8 hn0 hr_even hr2 hrn).le
    · simp only [pairEnergy_neg_pos, add_comm (negCycleEnergy r)]
      have h := pos_neg_lt_two_add_pos_mod0 hn8 hn0 (by omega : (n - r) % 2 = 0)
        (by omega : 2 ≤ n - r) (by omega : n - r ≤ n - 2)
      rw [show n - (n - r) = r by omega] at h; exact h.le
    · simp only [pairEnergy_neg_neg]
      have h1 := lem12_max (by omega : 5 < n) hn0 hr_even hr2 hrn
      have h2 := csc_four_add_csc_lt_two_add_csc (show (8 : ℝ) ≤ n by exact_mod_cast hn8)
      rw [negCycleEnergy_eq_csc_real (by decide : (4 : ℕ) % 4 = 0),
        negCycleEnergy_eq_csc_real (by omega : (n - 4) % 4 = 0),
        Nat.cast_sub (by omega : 4 ≤ n)] at h1
      rw [posCycleEnergy_eq_csc_real (by decide : (2 : ℕ) % 4 = 2),
        posCycleEnergy_eq_csc_real (by omega : (n - 2) % 4 = 2), Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast at h2 ⊢; linarith

private lemma even_extremal_mod2 {n r : ℕ} (hn6 : 6 ≤ n) (hn2 : n % 4 = 2)
    (hr_even : r % 2 = 0) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) (σ₁ σ₂ : ℤˣ) :
    pairEnergy r σ₁ (n - r) σ₂ ≤ posCycleEnergy 2 + negCycleEnergy (n - 2) := by
  rcases show n = 6 ∨ 10 ≤ n by omega with rfl | hn10
  · have hs : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rcases show r = 2 ∨ r = 4 by omega with rfl | rfl <;>
      rcases Int.units_eq_one_or σ₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ₂ with rfl | rfl <;> simp; linarith
  · rcases Int.units_eq_one_or σ₁ with rfl | rfl <;> rcases Int.units_eq_one_or σ₂ with rfl | rfl
    · simp only [pairEnergy_pos_pos]
      have h1 := cor1_even_aux (by omega : 4 ≤ n) (by omega) hr2 hrn hr_even
      have hcot := cot_lt_inv_sin_of_ge_two
        (show (2 : ℝ) ≤ (n - 2 : ℕ) by exact_mod_cast (by omega : 2 ≤ n - 2))
      rw [posCycleEnergy_eq_cot_real (by omega : (n - 2) % 4 = 0)] at h1
      rw [negCycleEnergy_eq_csc_real (by omega : (n - 2) % 4 = 0)]; linarith
    · simp only [pairEnergy_pos_neg]; exact l1_posNeg_max (by omega : 5 < n) hn2 hr_even hr2 hrn
    · simp only [pairEnergy_neg_pos]
      have h := l1_negPos_max_repaired (by omega : 5 < n) hn2 hr_even hr2 hrn; linarith
    · simp only [pairEnergy_neg_neg]
      have h1 := (lem13_repaired (by omega : 5 < n) hn2).2 r hr_even hr2 hrn
      have h2 := csc_four_add_cot_lt_two_add_csc
        (show (8 : ℝ) ≤ n by exact_mod_cast (by omega : 8 ≤ n))
      rw [negCycleEnergy_eq_csc_real (by decide : (4 : ℕ) % 4 = 0),
        negCycleEnergy_eq_cot_real (by omega : (n - 4) % 4 = 2),
        Nat.cast_sub (by omega : 4 ≤ n)] at h1
      rw [posCycleEnergy_eq_csc_real (by decide : (2 : ℕ) % 4 = 2),
        negCycleEnergy_eq_csc_real (by omega : (n - 2) % 4 = 0), Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast at h2 ⊢; linarith

/-- Extremal bounds for pairs of even cycles: for `4 ≤ n`, even `p, q ≥ 2` (`p + q ≤ n`), and
`σ₁, σ₂ : ℤˣ`, `pairEnergy p σ₁ q σ₂` is minimized at `[2⁻, 2⁻]` (`0`) and maximized by
`[2, n - 2]`, `[2, (n - 2)⁻]`, `[2, n - 3]`, or `[2, (n - 3)⁻]` by `n mod 4`. -/
theorem even_extremal_le {n p q : ℕ} (hn : 4 ≤ n) (hp_even : p % 2 = 0) (hq_even : q % 2 = 0)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    (0 = pairEnergy 2 (-1) 2 (-1) ∧ pairEnergy 2 (-1) 2 (-1) ≤ pairEnergy p σ₁ q σ₂) ∧
    (n % 4 = 0 → pairEnergy p σ₁ q σ₂ ≤ pairEnergy 2 1 (n - 2) 1) ∧
    (n % 4 = 2 → pairEnergy p σ₁ q σ₂ ≤ pairEnergy 2 1 (n - 2) (-1)) ∧
    (n % 4 = 1 → pairEnergy p σ₁ q σ₂ ≤ pairEnergy 2 1 (n - 3) 1) ∧
    (n % 4 = 3 → pairEnergy p σ₁ q σ₂ ≤ pairEnergy 2 1 (n - 3) (-1)) := by
  have hmin : pairEnergy 2 (-1) 2 (-1) = 0 := by simp
  have hm : ∀ k, q ≤ k → k % 2 = 0 → pairEnergy p σ₁ q σ₂ ≤ pairEnergy p σ₁ k σ₂ := by
    intro k hqk hk; unfold pairEnergy; gcongr; exact cycleEnergy_mono_even hq2 hqk hq_even hk σ₂
  refine ⟨⟨hmin.symm, hmin ▸ pairEnergy_nonneg hp2 hq2 σ₁ σ₂⟩,
    fun hn0 ↦ (hm (n - p) (by omega) (by omega)).trans
      (even_extremal_mod0 hn hn0 hp_even hp2 (by omega) σ₁ σ₂),
    fun hn2 ↦ (hm (n - p) (by omega) (by omega)).trans
      (even_extremal_mod2 (by omega) hn2 hp_even hp2 (by omega) σ₁ σ₂),
    fun hn1 ↦ ?_, fun hn3 ↦ ?_⟩
  · have h := even_extremal_mod0 (n := n - 1) (by omega) (by omega) hp_even hp2 (by omega) σ₁ σ₂
    simpa only [show n - 1 - 2 = n - 3 by omega, ← pairEnergy_pos_pos] using
      (hm (n - 1 - p) (by omega) (by omega)).trans h
  · have h := even_extremal_mod2 (n := n - 1) (by omega) (by omega) hp_even hp2 (by omega) σ₁ σ₂
    simpa only [show n - 1 - 2 = n - 3 by omega, ← pairEnergy_pos_neg] using
      (hm (n - 1 - p) (by omega) (by omega)).trans h

end Papers.arxiv_2004_04032
