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
# Energy Ordering and Extremal Values for Odd-Cycle Pairs

This module formalizes Section 3.2 ("Both cycles of odd length") of Hafeez and Farooq
(`arXiv:2004.04032v1`), establishing the monotonicity, extremal inequalities, and complete
energy ordering chains for pairs of odd-length directed cycles on `posCycleEnergy` and
`cycleEnergy`.

## Main declarations

* **Monotonicity and chain helpers**: `cycleEnergy_odd_eq`, `posCycleEnergy_odd_strictMono`,
  `posCycleEnergy_odd_mono`, `cycleEnergy_odd_strictMono`, `odd_pair_strictAntiOn`,
  `isChain_gt_append`, `isChain_gt_map_range`.
* **Diagonal ordering lemmas and corollary**: `lemn32`, `lemn33`, `lemn34`, `lemn35`, `cor31`.
* **Extremal bounds and complete ordering**: `odd_extremal_le`, `odd_extremal_even_le`,
  `odd_extremal_odd_le`, `odd_extremal_min_le`, `oddDiagList`, `oddLeftDownList`,
  `oddRightDownList`, `oddCompleteChain`, `odd_complete_ordering`,
  `odd_complete_ordering_explicit`, `odd_pair_mem_diag_and_bounds`.

## Source correspondence

* `main.tex` (Section 3.2, lines 770–853, `arXiv:2004.04032v1`):
  - Odd-cycle sign invariance (`E(C_r) = E(\boldsymbol{C}_r)`): `cycleEnergy_odd_eq`.
  - Lemma 3.14: `lemn32`.
  - Lemma 3.15: `lemn33`.
  - Lemma 3.16: `lemn34`.
  - Lemma 3.17: `lemn35`.
  - Corollary 3.18: `cor31`.
  - Theorem 3.19 (extremal odd-cycle energy): `odd_extremal_le`.
  - Theorem 3.20 (complete odd-cycle energy ordering): `odd_complete_ordering`,
    `odd_complete_ordering_explicit`, `odd_pair_mem_diag_and_bounds`.

## Formalization notes

None under the paper's standing cycle-length requirement (`p, q ≥ 2` for `D_n^s[p, q]`), which
excludes `r = n - 2` (`n - r - 1 = 1`) in `lemn34` and `lemn35` via `r ≤ n - 3` (`r ≤ n - 4`).
-/

@[expose] public section

open scoped Real

namespace Papers.arxiv_2004_04032

/-! ### Cycle-Energy Monotonicity and List Chain Helpers -/

section Helpers

/-- Every signed odd directed cycle has the same energy as the positive cycle of the same length. -/
theorem cycleEnergy_odd_eq {r : ℕ} (hr : Odd r) (σ : ℤˣ) :
    cycleEnergy r σ = posCycleEnergy r := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact cycleEnergy_one r
  · rw [cycleEnergy_neg_one, negCycleEnergy_eq_posCycleEnergy_of_odd (Nat.odd_iff.mp hr)]

/-- `posCycleEnergy` is strictly increasing on odd natural numbers `≥ 1`. -/
theorem posCycleEnergy_odd_strictMono {r₁ r₂ : ℕ} (h₁ : Odd r₁) (h₂ : Odd r₂)
    (hr₁ : 1 ≤ r₁) (hlt : r₁ < r₂) :
    posCycleEnergy r₁ < posCycleEnergy r₂ := by
  rw [posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp h₁),
    posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp h₂)]
  exact inv_sin_pi_div_two_mul_strictMonoOn
    (by exact_mod_cast hr₁ : (1 : ℝ) ≤ r₁)
    (by exact_mod_cast (hr₁.trans hlt.le) : (1 : ℝ) ≤ r₂)
    (by exact_mod_cast hlt : (r₁ : ℝ) < r₂)

/-- `posCycleEnergy` is monotone on odd natural numbers `≥ 1`. -/
theorem posCycleEnergy_odd_mono {r₁ r₂ : ℕ} (h₁ : Odd r₁) (h₂ : Odd r₂)
    (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    posCycleEnergy r₁ ≤ posCycleEnergy r₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  · exact (posCycleEnergy_odd_strictMono h₁ h₂ hr₁ hlt).le

/-- `cycleEnergy` is strictly increasing on odd natural numbers `≥ 1` for arbitrary cycle signs. -/
theorem cycleEnergy_odd_strictMono {r₁ r₂ : ℕ} (h₁ : Odd r₁) (h₂ : Odd r₂)
    (hr₁ : 1 ≤ r₁) (hlt : r₁ < r₂) (σ₁ σ₂ : ℤˣ) :
    cycleEnergy r₁ σ₁ < cycleEnergy r₂ σ₂ := by
  rw [cycleEnergy_odd_eq h₁ σ₁, cycleEnergy_odd_eq h₂ σ₂]
  exact posCycleEnergy_odd_strictMono h₁ h₂ hr₁ hlt

/-- `cycleEnergy` is monotone on odd natural numbers `≥ 1` for arbitrary cycle signs. -/
theorem cycleEnergy_odd_mono {r₁ r₂ : ℕ} (h₁ : Odd r₁) (h₂ : Odd r₂)
    (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) (σ₁ σ₂ : ℤˣ) :
    cycleEnergy r₁ σ₁ ≤ cycleEnergy r₂ σ₂ := by
  rw [cycleEnergy_odd_eq h₁ σ₁, cycleEnergy_odd_eq h₂ σ₂]
  exact posCycleEnergy_odd_mono h₁ h₂ hr₁ hle

/-- For `4 < n` with `Even n`, `r ↦ posCycleEnergy r + posCycleEnergy (n - r)` is strictly
decreasing on odd integers in `[2, n / 2]`. -/
theorem odd_pair_strictAntiOn {n : ℕ} (hn : 4 < n) (he : Even n) :
    StrictAntiOn (fun r : ℕ ↦ posCycleEnergy r + posCycleEnergy (n - r))
      {r : ℕ | Odd r ∧ 2 ≤ r ∧ r ≤ n / 2} := by
  intro r₁ ⟨hr₁_odd, hr₁_lo, hr₁_hi⟩ r₂ ⟨hr₂_odd, hr₂_lo, hr₂_hi⟩ hlt
  obtain ⟨k, rfl⟩ := he
  have hr₁_le : r₁ ≤ k := by omega
  have hr₂_le : r₂ ≤ k := by omega
  obtain ⟨m₁, rfl⟩ := hr₁_odd
  obtain ⟨m₂, rfl⟩ := hr₂_odd
  have hnr₁_odd : Odd (k + k - (2 * m₁ + 1)) := ⟨k - m₁ - 1, by omega⟩
  have hnr₂_odd : Odd (k + k - (2 * m₂ + 1)) := ⟨k - m₂ - 1, by omega⟩
  have hcast_n : (4 : ℝ) < ((k + k : ℕ) : ℝ) := by exact_mod_cast hn
  have hdiv : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  have hm₁ : ((2 * m₁ + 1 : ℕ) : ℝ) ∈ Set.Icc (2 : ℝ) (((k + k : ℕ) : ℝ) / 2) :=
    ⟨by exact_mod_cast hr₁_lo, by rw [hdiv]; exact_mod_cast hr₁_le⟩
  have hm₂ : ((2 * m₂ + 1 : ℕ) : ℝ) ∈ Set.Icc (2 : ℝ) (((k + k : ℕ) : ℝ) / 2) :=
    ⟨by exact_mod_cast hr₂_lo, by rw [hdiv]; exact_mod_cast hr₂_le⟩
  have hspec := (lemn2_part1 hcast_n).1 hm₁ hm₂ (by exact_mod_cast hlt)
  dsimp only at hspec ⊢
  rw [posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp ⟨m₁, rfl⟩),
    posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp hnr₁_odd),
    posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp ⟨m₂, rfl⟩),
    posCycleEnergy_eq_csc_of_odd (Nat.odd_iff.mp hnr₂_odd),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  exact hspec

private lemma odd_pair_le_three_sub_three {n r : ℕ} (hn : 6 ≤ n) (he : Even n)
    (hr : Odd r) (hlo : 2 ≤ r) (hhi : r ≤ n - 2) :
    posCycleEnergy r + posCycleEnergy (n - r) ≤ posCycleEnergy 3 + posCycleEnergy (n - 3) := by
  have hr3 : 3 ≤ r := by obtain ⟨k, _⟩ := hr; omega
  have hnr_odd : Odd (n - r) := by
    obtain ⟨k, rfl⟩ := he; obtain ⟨m, rfl⟩ := hr; exact ⟨k - m - 1, by omega⟩
  have hnr3 : 3 ≤ n - r := by obtain ⟨k, _⟩ := hnr_odd; omega
  have h3_mem : 3 ∈ {x : ℕ | Odd x ∧ 2 ≤ x ∧ x ≤ n / 2} := ⟨by decide, by decide, by omega⟩
  by_cases hmid : r ≤ n / 2
  · rcases eq_or_lt_of_le hr3 with rfl | hgt
    · rfl
    · exact (odd_pair_strictAntiOn (by omega) he h3_mem ⟨hr, hlo, hmid⟩ hgt).le
  · have hnr_hi : n - r ≤ n / 2 := by obtain ⟨k, rfl⟩ := he; omega
    have hrew : posCycleEnergy r + posCycleEnergy (n - r) =
        posCycleEnergy (n - r) + posCycleEnergy (n - (n - r)) := by
      rw [Nat.sub_sub_self (by omega), add_comm]
    rw [hrew]
    rcases eq_or_lt_of_le hnr3 with h3eq | hgt
    · rw [← h3eq]
    · exact (odd_pair_strictAntiOn (by omega) he h3_mem ⟨hnr_odd, by omega, hnr_hi⟩ hgt).le

/-- Appending two strictly descending `ℝ`-chains whose boundary link decreases strictly yields a
strictly descending chain. -/
theorem isChain_gt_append {l₁ l₂ : List ℝ} (h₁ : l₁.IsChain (· > ·))
    (h₂ : l₂.IsChain (· > ·)) (hjoin : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a > b) :
    (l₁ ++ l₂).IsChain (· > ·) :=
  List.isChain_append.mpr ⟨h₁, h₂, hjoin⟩

/-- A list `(List.range k).map g` is strictly descending (`List.IsChain (· > ·)`) whenever every
consecutive step `i + 1 < k` satisfies `g (i + 1) < g i`. -/
theorem isChain_gt_map_range {k : ℕ} {g : ℕ → ℝ}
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

end Helpers

/-! ### Canonical Descending Chain Builders -/

section ChainBuilders

/-- Energy sum of a pair of positive odd cycles `(p.1, p.2)`. -/
noncomputable def oddPairEnergy (p : ℕ × ℕ) : ℝ :=
  posCycleEnergy p.1 + posCycleEnergy p.2

/-- Definitional unfolding of `oddPairEnergy`. -/
lemma oddPairEnergy_def (p : ℕ × ℕ) :
    oddPairEnergy p = posCycleEnergy p.1 + posCycleEnergy p.2 :=
  rfl

/-- Evaluation of `oddPairEnergy` on an ordered pair `(a, b)`. -/
@[simp, grind =]
theorem oddPairEnergy_pair (a b : ℕ) :
    oddPairEnergy (a, b) = posCycleEnergy a + posCycleEnergy b :=
  rfl

/-- Diagonal descending list of odd pairs `(3, m - 3), (5, m - 5), ...` up to the midpoint for
even `m ≥ 6`. -/
def oddDiagList (m : ℕ) : List (ℕ × ℕ) :=
  (List.range ((m - 2) / 4)).map fun i ↦ (3 + 2 * i, m - (3 + 2 * i))

/-- Fixed-second-coordinate descending list `(hi, q), (hi - 2, q), ..., (3, q)` for odd `hi`. -/
def oddLeftDownList (hi q : ℕ) : List (ℕ × ℕ) :=
  (List.range ((hi - 1) / 2)).map fun i ↦ (hi - 2 * i, q)

/-- Fixed-first-coordinate descending list `(p, hi), (p, hi - 2), ..., (p, 3)` for odd `hi`. -/
def oddRightDownList (p hi : ℕ) : List (ℕ × ℕ) :=
  (List.range ((hi - 1) / 2)).map fun i ↦ (p, hi - 2 * i)

/-- First coordinate of the midpoint pair in the complete ordering for order `n`. -/
def oddMidFirst (n : ℕ) : ℕ :=
  let m := 2 * (n / 2)
  if m % 4 = 0 then (m - 2) / 2 else m / 2

/-- Second coordinate of the midpoint pair in the complete ordering for order `n`. -/
def oddMidSecond (n : ℕ) : ℕ :=
  let m := 2 * (n / 2)
  if m % 4 = 0 then (m + 2) / 2 else m / 2

/-- Canonical complete descending odd-pair chain for even cycle-sum cap `m`. -/
def oddCompleteChainEven (m : ℕ) : List (ℕ × ℕ) :=
  if m % 4 = 0 then
    oddDiagList m ++ oddLeftDownList ((m - 6) / 2) ((m + 2) / 2) ++
      oddRightDownList 3 ((m - 2) / 2)
  else
    oddDiagList m ++ oddLeftDownList ((m - 4) / 2) (m / 2) ++
      oddRightDownList 3 ((m - 4) / 2)

/-- Canonical complete descending odd-pair chain for order `n` (`n ≥ 6`). -/
def oddCompleteChain (n : ℕ) : List (ℕ × ℕ) :=
  oddCompleteChainEven (2 * (n / 2))

/-- Initial pair `(3, m - 3)` of `oddDiagList m` for `6 ≤ m`. -/
theorem oddDiagList_head? {m : ℕ} (hm : 6 ≤ m) :
    (oddDiagList m).head? = some (3, m - 3) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m - 2) / 4 ≠ 0)
  simp [oddDiagList, hk, List.range_succ_eq_map]

/-- Final midpoint pair `((m - 2) / 2, (m + 2) / 2)` of `oddDiagList m` when `m ≡ 0 (mod 4)`. -/
theorem oddDiagList_getLast?_mod0 {m : ℕ} (hm : 8 ≤ m) (hmod : m % 4 = 0) :
    (oddDiagList m).getLast? = some ((m - 2) / 2, (m + 2) / 2) := by
  rw [oddDiagList, getLast?_map_range _ (by omega)]
  congr 1; ext <;> omega

/-- Final midpoint pair `(m / 2, m / 2)` of `oddDiagList m` when `m ≡ 2 (mod 4)`. -/
theorem oddDiagList_getLast?_mod2 {m : ℕ} (hm : 6 ≤ m) (hmod : m % 4 = 2) :
    (oddDiagList m).getLast? = some (m / 2, m / 2) := by
  rw [oddDiagList, getLast?_map_range _ (by omega)]
  congr 1; ext <;> omega

/-- Initial pair `(hi, q)` of `oddLeftDownList hi q` when `3 ≤ hi`. -/
theorem oddLeftDownList_head? {hi q : ℕ} (hhi : 3 ≤ hi) :
    (oddLeftDownList hi q).head? = some (hi, q) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (hi - 1) / 2 ≠ 0)
  simp [oddLeftDownList, hk, List.range_succ_eq_map]

/-- Final pair `(3, q)` of `oddLeftDownList hi q` for odd `hi ≥ 3`. -/
theorem oddLeftDownList_getLast? {hi q : ℕ} (hodd : Odd hi) (hhi : 3 ≤ hi) :
    (oddLeftDownList hi q).getLast? = some (3, q) := by
  rw [oddLeftDownList, getLast?_map_range _ (by omega)]
  obtain ⟨t, rfl⟩ := hodd
  congr 1; ext <;> omega

/-- Initial pair `(p, hi)` of `oddRightDownList p hi` when `3 ≤ hi`. -/
theorem oddRightDownList_head? {p hi : ℕ} (hhi : 3 ≤ hi) :
    (oddRightDownList p hi).head? = some (p, hi) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (hi - 1) / 2 ≠ 0)
  simp [oddRightDownList, hk, List.range_succ_eq_map]

/-- Final pair `(p, 3)` of `oddRightDownList p hi` for odd `hi ≥ 3`. -/
theorem oddRightDownList_getLast? {p hi : ℕ} (hodd : Odd hi) (hhi : 3 ≤ hi) :
    (oddRightDownList p hi).getLast? = some (p, 3) := by
  rw [oddRightDownList, getLast?_map_range _ (by omega)]
  obtain ⟨t, rfl⟩ := hodd
  congr 1; ext <;> omega

/-- Strictly decreasing `oddPairEnergy` ordering along `oddDiagList m` for even `m ≥ 6`. -/
theorem oddDiagList_isChain {m : ℕ} (hm : 6 ≤ m) (he : Even m) :
    ((oddDiagList m).map oddPairEnergy).IsChain (· > ·) := by
  rw [oddDiagList, List.map_map]
  refine isChain_gt_map_range fun i hi ↦ ?_
  dsimp only [Function.comp_apply, oddPairEnergy_pair]
  have hr₁ : Odd (3 + 2 * i) := ⟨i + 1, by omega⟩
  have hr₂ : Odd (3 + 2 * (i + 1)) := ⟨i + 2, by omega⟩
  have hle : 3 + 2 * (i + 1) ≤ m / 2 := by obtain ⟨k, rfl⟩ := he; omega
  exact odd_pair_strictAntiOn (by omega) he ⟨hr₁, by omega, by omega⟩ ⟨hr₂, by omega, hle⟩
    (by omega)

/-- Strictly decreasing `oddPairEnergy` ordering along `oddLeftDownList hi q` for odd `hi`. -/
theorem oddLeftDownList_isChain {hi q : ℕ} (hhi : Odd hi) :
    ((oddLeftDownList hi q).map oddPairEnergy).IsChain (· > ·) := by
  rw [oddLeftDownList, List.map_map]
  refine isChain_gt_map_range fun i hi_lt ↦ ?_
  dsimp only [Function.comp_apply, oddPairEnergy_pair]
  obtain ⟨t, rfl⟩ := hhi
  have h1 : Odd (2 * t + 1 - 2 * i) := ⟨t - i, by omega⟩
  have h2 : Odd (2 * t + 1 - 2 * (i + 1)) := ⟨t - (i + 1), by omega⟩
  linarith [posCycleEnergy_odd_strictMono h2 h1 (by omega) (by omega)]

/-- Strictly decreasing `oddPairEnergy` ordering along `oddRightDownList p hi` for odd `hi`. -/
theorem oddRightDownList_isChain {p hi : ℕ} (hhi : Odd hi) :
    ((oddRightDownList p hi).map oddPairEnergy).IsChain (· > ·) := by
  rw [oddRightDownList, List.map_map]
  refine isChain_gt_map_range fun i hi_lt ↦ ?_
  dsimp only [Function.comp_apply, oddPairEnergy_pair]
  obtain ⟨t, rfl⟩ := hhi
  have h1 : Odd (2 * t + 1 - 2 * i) := ⟨t - i, by omega⟩
  have h2 : Odd (2 * t + 1 - 2 * (i + 1)) := ⟨t - (i + 1), by omega⟩
  linarith [posCycleEnergy_odd_strictMono h2 h1 (by omega) (by omega)]

private lemma oddLeftDownList_eq_nil {hi q : ℕ} (hhi : hi ≤ 2) : oddLeftDownList hi q = [] := by
  simp [oddLeftDownList, show (hi - 1) / 2 = 0 by omega]

private lemma oddRightDownList_eq_nil {p hi : ℕ} (hhi : hi ≤ 2) : oddRightDownList p hi = [] := by
  simp [oddRightDownList, show (hi - 1) / 2 = 0 by omega]

private lemma isChain_gt_pair_join {l₁ l₂ : List (ℕ × ℕ)}
    (h₁ : (l₁.map oddPairEnergy).IsChain (· > ·)) (h₂ : (l₂.map oddPairEnergy).IsChain (· > ·))
    {p₁ p₂ : ℕ × ℕ} (hlast : l₁.getLast? = some p₁) (hhead : l₂.head? = some p₂)
    (hlt : oddPairEnergy p₂ < oddPairEnergy p₁) :
    ((l₁ ++ l₂).map oddPairEnergy).IsChain (· > ·) := by
  rw [List.map_append]
  refine isChain_gt_append h₁ h₂ fun a ha b hb ↦ ?_
  rw [map_getLast?, hlast] at ha
  rw [List.head?_map, hhead] at hb
  simp only [Option.map_some, Option.mem_some_iff] at ha hb
  rw [← ha, ← hb]
  exact hlt

private lemma oddLeftDownList_ne_nil {hi q : ℕ} (hhi : 3 ≤ hi) : oddLeftDownList hi q ≠ [] := by
  intro h; have hh := oddLeftDownList_head? (q := q) hhi; rw [h] at hh; simp at hh

/-- Strictly decreasing `oddPairEnergy` ordering along `oddCompleteChainEven m` for even `m ≥ 6`. -/
theorem oddCompleteChainEven_isChain {m : ℕ} (hm : 6 ≤ m) (he : Even m) :
    ((oddCompleteChainEven m).map oddPairEnergy).IsChain (· > ·) := by
  have hdiag := oddDiagList_isChain hm he
  have h3_odd : Odd 3 := by decide
  by_cases hmod : m % 4 = 0
  · simp only [oddCompleteChainEven, hmod, ↓reduceIte]
    have hm1_odd : Odd ((m - 2) / 2) := ⟨(m - 4) / 4, by omega⟩
    have hm3_odd : Odd ((m - 6) / 2) := ⟨(m - 8) / 4, by omega⟩
    have hright := oddRightDownList_isChain (p := 3) hm1_odd
    by_cases hm8 : m = 8
    · subst hm8
      rw [oddLeftDownList_eq_nil (by decide), List.append_nil]
      refine isChain_gt_pair_join hdiag hright (oddDiagList_getLast?_mod0 (by omega) hmod)
        (oddRightDownList_head? (by omega)) ?_
      simp only [oddPairEnergy_pair]
      linarith [posCycleEnergy_odd_strictMono h3_odd (by decide : Odd 5) (by omega) (by decide)]
    · have h12 := isChain_gt_pair_join hdiag (oddLeftDownList_isChain (q := (m + 2) / 2) hm3_odd)
        (oddDiagList_getLast?_mod0 (by omega) hmod) (oddLeftDownList_head? (by omega)) (by
          simp only [oddPairEnergy_pair]
          linarith [posCycleEnergy_odd_strictMono hm3_odd hm1_odd (by omega) (by omega)])
      have hlast : (oddDiagList m ++ oddLeftDownList ((m - 6) / 2) ((m + 2) / 2)).getLast? =
          some (3, (m + 2) / 2) := by
        rw [List.getLast?_append_of_ne_nil _ (oddLeftDownList_ne_nil (by omega)),
          oddLeftDownList_getLast? hm3_odd (by omega)]
      have hm2_odd : Odd ((m + 2) / 2) := ⟨m / 4, by omega⟩
      exact isChain_gt_pair_join h12 hright hlast (oddRightDownList_head? (by omega)) (by
        simp only [oddPairEnergy_pair]
        linarith [posCycleEnergy_odd_strictMono hm1_odd hm2_odd (by omega) (by omega)])
  · have hmod2 : m % 4 = 2 := by obtain ⟨k, rfl⟩ := he; omega
    simp only [oddCompleteChainEven, hmod, ↓reduceIte]
    have hm_odd : Odd (m / 2) := ⟨(m - 2) / 4, by omega⟩
    have hm4_odd : Odd ((m - 4) / 2) := ⟨(m - 6) / 4, by omega⟩
    by_cases hm6 : m = 6
    · subst hm6
      rw [oddLeftDownList_eq_nil (by decide), oddRightDownList_eq_nil (by decide),
        List.append_nil, List.append_nil]
      exact hdiag
    · have h12 := isChain_gt_pair_join hdiag (oddLeftDownList_isChain (q := m / 2) hm4_odd)
        (oddDiagList_getLast?_mod2 hm hmod2) (oddLeftDownList_head? (by omega)) (by
          simp only [oddPairEnergy_pair]
          linarith [posCycleEnergy_odd_strictMono hm4_odd hm_odd (by omega) (by omega)])
      have hlast : (oddDiagList m ++ oddLeftDownList ((m - 4) / 2) (m / 2)).getLast? =
          some (3, m / 2) := by
        rw [List.getLast?_append_of_ne_nil _ (oddLeftDownList_ne_nil (by omega)),
          oddLeftDownList_getLast? hm4_odd (by omega)]
      exact isChain_gt_pair_join h12 (oddRightDownList_isChain (p := 3) hm4_odd) hlast
        (oddRightDownList_head? (by omega)) (by
          simp only [oddPairEnergy_pair]
          linarith [posCycleEnergy_odd_strictMono hm4_odd hm_odd (by omega) (by omega)])

/-- Strictly decreasing `oddPairEnergy` ordering along `oddCompleteChain n` for `6 ≤ n`. -/
theorem oddCompleteChain_isChain {n : ℕ} (hn : 6 ≤ n) :
    ((oddCompleteChain n).map oddPairEnergy).IsChain (· > ·) :=
  oddCompleteChainEven_isChain (by omega) ⟨n / 2, by omega⟩

end ChainBuilders

/-! ### Section 3.2 Lemmas, Corollary, Extremal Bounds, and Complete Ordering -/

section Section32

/-- Diagonal odd-pair ordering and maximum at `r = 3` for `5 < n` and `n ≡ 0 (mod 4)`. -/
theorem lemn32 {n : ℕ} (hn : 5 < n) (hmod : n % 4 = 0) :
    (∀ r : ℕ, 2 ≤ r → r ≤ n - 2 → Odd r →
      posCycleEnergy r + posCycleEnergy (n - r) ≤ posCycleEnergy 3 + posCycleEnergy (n - 3)) ∧
    (((oddDiagList n).map oddPairEnergy).IsChain (· > ·) ∧
      (oddDiagList n).head? = some (3, n - 3) ∧
      (oddDiagList n).getLast? = some ((n - 2) / 2, (n + 2) / 2)) := by
  have he : Even n := ⟨n / 2, by omega⟩
  refine ⟨fun r hlo hhi hr ↦ odd_pair_le_three_sub_three (by omega) he hr hlo hhi,
    oddDiagList_isChain (by omega) he, oddDiagList_head? (by omega),
    oddDiagList_getLast?_mod0 (by omega) hmod⟩

/-- Diagonal odd-pair ordering and maximum at `r = 3` for `5 < n` and `n ≡ 2 (mod 4)`. -/
theorem lemn33 {n : ℕ} (hn : 5 < n) (hmod : n % 4 = 2) :
    (∀ r : ℕ, 2 ≤ r → r ≤ n - 2 → Odd r →
      posCycleEnergy r + posCycleEnergy (n - r) ≤ posCycleEnergy 3 + posCycleEnergy (n - 3)) ∧
    (((oddDiagList n).map oddPairEnergy).IsChain (· > ·) ∧
      (oddDiagList n).head? = some (3, n - 3) ∧
      (oddDiagList n).getLast? = some (n / 2, n / 2)) := by
  have he : Even n := ⟨n / 2, by omega⟩
  refine ⟨fun r hlo hhi hr ↦ odd_pair_le_three_sub_three (by omega) he hr hlo hhi,
    oddDiagList_isChain (by omega) he, oddDiagList_head? (by omega),
    oddDiagList_getLast?_mod2 (by omega) hmod⟩

/-- Shifted diagonal odd-pair ordering and maximum at `r = 3` for `5 < n` and `n ≡ 1 (mod 4)`
(with `r ≤ n - 3`, matching the cycle-length requirement `2 ≤ n - r - 1`). -/
theorem lemn34 {n : ℕ} (hn : 5 < n) (hmod : n % 4 = 1) :
    (∀ r : ℕ, 2 ≤ r → r ≤ n - 3 → Odd r →
      posCycleEnergy r + posCycleEnergy (n - r - 1) ≤ posCycleEnergy 3 + posCycleEnergy (n - 4)) ∧
    (((oddDiagList (n - 1)).map oddPairEnergy).IsChain (· > ·) ∧
      (oddDiagList (n - 1)).head? = some (3, n - 4) ∧
      (oddDiagList (n - 1)).getLast? = some ((n - 3) / 2, (n + 1) / 2)) := by
  have hm := lemn32 (n := n - 1) (by omega) (by omega)
  have h1 : n - 1 - 3 = n - 4 := by omega
  refine ⟨fun r hlo hhi hr ↦ ?_, ?_⟩
  · simpa [Nat.sub_sub, add_comm r 1, h1] using hm.1 r hlo (by omega) hr
  · simpa only [h1, show (n - 1 - 2) / 2 = (n - 3) / 2 by omega,
      show (n - 1 + 2) / 2 = (n + 1) / 2 by omega] using hm.2

/-- Shifted diagonal odd-pair ordering and maximum at `r = 3` for `5 < n` and `n ≡ 3 (mod 4)`
(with `r ≤ n - 3`, matching the cycle-length requirement `2 ≤ n - r - 1`). -/
theorem lemn35 {n : ℕ} (hn : 5 < n) (hmod : n % 4 = 3) :
    (∀ r : ℕ, 2 ≤ r → r ≤ n - 3 → Odd r →
      posCycleEnergy r + posCycleEnergy (n - r - 1) ≤ posCycleEnergy 3 + posCycleEnergy (n - 4)) ∧
    (((oddDiagList (n - 1)).map oddPairEnergy).IsChain (· > ·) ∧
      (oddDiagList (n - 1)).head? = some (3, n - 4) ∧
      (oddDiagList (n - 1)).getLast? = some ((n - 1) / 2, (n - 1) / 2)) := by
  have hm := lemn33 (n := n - 1) (by omega) (by omega)
  have h1 : n - 1 - 3 = n - 4 := by omega
  refine ⟨fun r hlo hhi hr ↦ ?_, ?_⟩
  · simpa [Nat.sub_sub, add_comm r 1, h1] using hm.1 r hlo (by omega) hr
  · simpa only [h1] using hm.2

/-- Even-order upper bound for odd complementary cycle pairs (`6 ≤ n`, `Even n`). -/
theorem cor31_even {n r : ℕ} (hn : 6 ≤ n) (he : Even n) (hr : Odd r)
    (hlo : 3 ≤ r) (hhi : r ≤ n - 3) :
    posCycleEnergy r + posCycleEnergy (n - r) ≤ posCycleEnergy 3 + posCycleEnergy (n - 3) :=
  odd_pair_le_three_sub_three hn he hr (by omega) (by omega)

/-- Odd-order upper bound for odd complementary cycle pairs (`7 ≤ n`, `Odd n`). -/
theorem cor31_odd {n r : ℕ} (hn : 7 ≤ n) (ho : Odd n) (hr : Odd r)
    (hlo : 3 ≤ r) (hhi : r ≤ n - 4) :
    posCycleEnergy r + posCycleEnergy (n - r - 1) ≤ posCycleEnergy 3 + posCycleEnergy (n - 4) := by
  have he : Even (n - 1) := by obtain ⟨k, rfl⟩ := ho; exact ⟨k, by omega⟩
  simpa [Nat.sub_sub, add_comm r 1] using
    odd_pair_le_three_sub_three (n := n - 1) (by omega) he hr (by omega) (by omega)

/-- Combined odd complementary cycle-pair upper bounds for `5 < n` and odd `r`. -/
theorem cor31 {n r : ℕ} (hn : 5 < n) (hr : Odd r) :
    (Even n → 3 ≤ r → r ≤ n - 3 →
      posCycleEnergy r + posCycleEnergy (n - r) ≤ posCycleEnergy 3 + posCycleEnergy (n - 3)) ∧
    (Odd n → 3 ≤ r → r ≤ n - 4 →
      posCycleEnergy r + posCycleEnergy (n - r - 1) ≤ posCycleEnergy 3 + posCycleEnergy (n - 4)) :=
  ⟨fun he h1 h2 ↦ cor31_even (by obtain ⟨k, rfl⟩ := he; omega) he hr h1 h2,
   fun ho h1 h2 ↦ cor31_odd (by obtain ⟨k, rfl⟩ := ho; omega) ho hr h1 h2⟩

/-- Maximal energy bound for odd-cycle pairs of order `p, q ≥ 3` with `p + q ≤ n` (`Even n`). -/
theorem odd_extremal_even_le {n p q : ℕ} (hn : 6 ≤ n) (he : Even n) (hp : Odd p) (hq : Odd q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤ posCycleEnergy 3 + posCycleEnergy (n - 3) := by
  rw [cycleEnergy_odd_eq hp σ₁, cycleEnergy_odd_eq hq σ₂]
  have hnp_odd : Odd (n - p) := by
    obtain ⟨k, rfl⟩ := he; obtain ⟨m, rfl⟩ := hp; exact ⟨k - m - 1, by omega⟩
  have hq_le : q ≤ n - p := by omega
  have hmono := posCycleEnergy_odd_mono hq hnp_odd (by omega) hq_le
  have hcor := cor31_even hn he hp hp3 (by omega)
  linarith

/-- Maximal energy bound for odd-cycle pairs of order `p, q ≥ 3` with `p + q ≤ n` (`Odd n`). -/
theorem odd_extremal_odd_le {n p q : ℕ} (hn : 7 ≤ n) (ho : Odd n) (hp : Odd p) (hq : Odd q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤ posCycleEnergy 3 + posCycleEnergy (n - 4) := by
  have he : Even (n - 1) := by obtain ⟨k, rfl⟩ := ho; exact ⟨k, by omega⟩
  have hpq_le : p + q ≤ n - 1 := by
    obtain ⟨a, ha⟩ := ho; obtain ⟨b, rfl⟩ := hp; obtain ⟨c, rfl⟩ := hq; omega
  have hres := odd_extremal_even_le (n := n - 1) (by omega) he hp hq hp3 hq3 hpq_le σ₁ σ₂
  simpa [show n - 1 - 3 = n - 4 by omega] using hres

/-- Minimal energy bound and equality characterization for odd-cycle pairs of order `p, q ≥ 3`. -/
theorem odd_extremal_min_le {p q : ℕ} (hp : Odd p) (hq : Odd q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (σ₁ σ₂ : ℤˣ) :
    posCycleEnergy 3 + posCycleEnergy 3 ≤ cycleEnergy p σ₁ + cycleEnergy q σ₂ ∧
      (posCycleEnergy 3 + posCycleEnergy 3 = cycleEnergy p σ₁ + cycleEnergy q σ₂ ↔
        p = 3 ∧ q = 3) := by
  rw [cycleEnergy_odd_eq hp σ₁, cycleEnergy_odd_eq hq σ₂]
  have h3_odd : Odd 3 := by decide
  have hp_le := posCycleEnergy_odd_mono h3_odd hp (by omega) hp3
  have hq_le := posCycleEnergy_odd_mono h3_odd hq (by omega) hq3
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩⟩
  by_contra hne
  rcases Nat.eq_or_lt_of_le hp3 with rfl | hp_lt
  · have hstrict := posCycleEnergy_odd_strictMono h3_odd hq (by omega) (by omega)
    linarith
  · have hstrict := posCycleEnergy_odd_strictMono h3_odd hp (by omega) hp_lt
    linarith

/-- Extremal energy bounds (even maximal, odd maximal, and minimal with equality iff) for all
`6 ≤ n`, odd `p, q ≥ 3` with `p + q ≤ n`, and arbitrary cycle signs `σ₁, σ₂ : ℤˣ`. -/
theorem odd_extremal_le {n p q : ℕ} (hn : 6 ≤ n) (hp : Odd p) (hq : Odd q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p + q ≤ n) (σ₁ σ₂ : ℤˣ) :
    (Even n → cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤ posCycleEnergy 3 + posCycleEnergy (n - 3)) ∧
    (Odd n → cycleEnergy p σ₁ + cycleEnergy q σ₂ ≤ posCycleEnergy 3 + posCycleEnergy (n - 4)) ∧
    (posCycleEnergy 3 + posCycleEnergy 3 ≤ cycleEnergy p σ₁ + cycleEnergy q σ₂ ∧
      (posCycleEnergy 3 + posCycleEnergy 3 = cycleEnergy p σ₁ + cycleEnergy q σ₂ ↔
        p = 3 ∧ q = 3)) :=
  ⟨fun he ↦ odd_extremal_even_le hn he hp hq hp3 hq3 hpq σ₁ σ₂,
   fun ho ↦ odd_extremal_odd_le (by obtain ⟨k, rfl⟩ := ho; omega) ho hp hq hp3 hq3 hpq σ₁ σ₂,
   odd_extremal_min_le hp hq hp3 hq3 σ₁ σ₂⟩

/-- Complete energy ordering in all four residue classes modulo `4` (`8 ≤ n`, `9 ≤ n`, `6 ≤ n`,
`7 ≤ n`) with exact head and tail endpoints. -/
theorem odd_complete_ordering {n : ℕ} (hn : 5 < n) :
    ((n % 4 = 0 →
      oddCompleteChain n =
        oddDiagList n ++ oddLeftDownList ((n - 6) / 2) ((n + 2) / 2) ++
          oddRightDownList 3 ((n - 2) / 2)) ∧
     (n % 4 = 1 →
      oddCompleteChain n =
        oddDiagList (n - 1) ++ oddLeftDownList ((n - 7) / 2) ((n + 1) / 2) ++
          oddRightDownList 3 ((n - 3) / 2)) ∧
     (n % 4 = 2 →
      oddCompleteChain n =
        oddDiagList n ++ oddLeftDownList ((n - 4) / 2) (n / 2) ++
          oddRightDownList 3 ((n - 4) / 2)) ∧
     (n % 4 = 3 →
      oddCompleteChain n =
        oddDiagList (n - 1) ++ oddLeftDownList ((n - 5) / 2) ((n - 1) / 2) ++
          oddRightDownList 3 ((n - 5) / 2))) ∧
    ((oddCompleteChain n).map oddPairEnergy).IsChain (· > ·) ∧
    (oddCompleteChain n).head? = some (3, 2 * (n / 2) - 3) ∧
    (oddCompleteChain n).getLast? = some (3, 3) := by
  have hn6 : 6 ≤ n := by omega
  refine ⟨⟨fun hmod ↦ ?_, fun hmod ↦ ?_, fun hmod ↦ ?_, fun hmod ↦ ?_⟩,
    oddCompleteChain_isChain hn6, ?_, ?_⟩
  · have hm : 2 * (n / 2) = n := by omega
    simp [oddCompleteChain, oddCompleteChainEven, hm, hmod]
  · have hm : 2 * (n / 2) = n - 1 := by omega
    have hm0 : (n - 1) % 4 = 0 := by omega
    simp [oddCompleteChain, oddCompleteChainEven, hm, hm0,
      show (n - 1 - 6) / 2 = (n - 7) / 2 by omega,
      show (n - 1 + 2) / 2 = (n + 1) / 2 by omega,
      show (n - 1 - 2) / 2 = (n - 3) / 2 by omega]
  · have hm : 2 * (n / 2) = n := by omega
    simp [oddCompleteChain, oddCompleteChainEven, hm, show n % 4 ≠ 0 by omega]
  · have hm : 2 * (n / 2) = n - 1 := by omega
    simp [oddCompleteChain, oddCompleteChainEven, hm, show (n - 1) % 4 ≠ 0 by omega,
      show (n - 1 - 4) / 2 = (n - 5) / 2 by omega]
  · have hm6 : 6 ≤ 2 * (n / 2) := by omega
    have hdiag_ne : oddDiagList (2 * (n / 2)) ≠ [] := by
      intro h; have hh := oddDiagList_head? hm6; rw [h] at hh; simp at hh
    rw [oddCompleteChain, oddCompleteChainEven]
    split_ifs <;>
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hdiag_ne, oddDiagList_head? hm6]
  · rw [oddCompleteChain, oddCompleteChainEven]
    have hr_ne : ∀ p hi, 3 ≤ hi → oddRightDownList p hi ≠ [] := fun p hi hhi h ↦ by
      have hh := oddRightDownList_head? (p := p) hhi; rw [h] at hh; simp at hh
    split_ifs with hmod
    · have hodd : Odd ((2 * (n / 2) - 2) / 2) := ⟨(2 * (n / 2) - 4) / 4, by omega⟩
      rw [List.getLast?_append_of_ne_nil _ (hr_ne _ _ (by omega)),
        oddRightDownList_getLast? hodd (by omega)]
    · by_cases hm6 : 2 * (n / 2) = 6
      · simp [hm6, oddLeftDownList_eq_nil, oddRightDownList_eq_nil, oddDiagList_getLast?_mod2]
      · have hodd : Odd ((2 * (n / 2) - 4) / 2) := ⟨(2 * (n / 2) - 6) / 4, by omega⟩
        rw [List.getLast?_append_of_ne_nil _ (hr_ne _ _ (by omega)),
          oddRightDownList_getLast? hodd (by omega)]

private lemma oddDiagList_cons_mod0 {m : ℕ} (hm : 12 ≤ m) (hmod : m % 4 = 0) :
    oddDiagList m = (3, m - 3) ::
      ((List.range ((m - 12) / 4)).map fun i ↦ (5 + 2 * i, m - (5 + 2 * i))) ++
      [((m - 2) / 2, (m + 2) / 2)] := by
  have hk : (m - 2) / 4 = (m - 12) / 4 + 2 := by omega
  rw [oddDiagList, hk, List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ,
    List.map_append, List.map_singleton, List.cons_append]
  simp only [mul_zero, add_zero]
  refine congrArg (List.cons (3, m - 3)) (congrArg₂ (· ++ ·) ?_ ?_)
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega
  · simp only [List.singleton_inj, Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega

private lemma oddDiagList_cons_mod2 {m : ℕ} (hm : 14 ≤ m) (hmod : m % 4 = 2) :
    oddDiagList m = (3, m - 3) :: (5, m - 5) ::
      ((List.range ((m - 14) / 4)).map fun i ↦ (7 + 2 * i, m - (7 + 2 * i))) ++
      [(m / 2, m / 2)] := by
  have hk : (m - 2) / 4 = (m - 14) / 4 + 3 := by omega
  rw [oddDiagList, hk, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ,
    List.map_append, List.map_singleton, List.cons_append, List.cons_append]
  simp only [mul_zero, add_zero]
  refine congrArg (List.cons (3, m - 3)) (congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) ?_ ?_))
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega
  · simp only [List.singleton_inj, Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega

private lemma oddLeftDownList_cons_mod0 {m : ℕ} (hm : 12 ≤ m) (hmod : m % 4 = 0) :
    oddLeftDownList ((m - 6) / 2) ((m + 2) / 2) =
      ((m - 6) / 2, (m + 2) / 2) ::
        ((List.range ((m - 10) / 4)).map fun i ↦ ((m - 10) / 2 - 2 * i, (m + 2) / 2)) := by
  have hk : ((m - 6) / 2 - 1) / 2 = (m - 10) / 4 + 1 := by omega
  rw [oddLeftDownList, hk, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [mul_zero, tsub_zero]
  refine congrArg (List.cons ((m - 6) / 2, (m + 2) / 2)) (List.map_congr_left fun i _ ↦ ?_)
  simp only [Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega

private lemma oddLeftDownList_cons_last {hi q : ℕ} (hodd : Odd hi) (hhi : 5 ≤ hi) :
    oddLeftDownList hi q =
      (hi, q) :: ((List.range ((hi - 5) / 2)).map fun i ↦ (hi - 2 - 2 * i, q)) ++ [(3, q)] := by
  obtain ⟨t, rfl⟩ := hodd
  have hk : (2 * t + 1 - 1) / 2 = (2 * t + 1 - 5) / 2 + 2 := by omega
  rw [oddLeftDownList, hk, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.range_succ, List.map_append, List.map_singleton, List.cons_append]
  simp only [mul_zero, tsub_zero]
  refine congrArg (List.cons (2 * t + 1, q)) (congrArg₂ (· ++ ·) ?_ ?_)
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega
  · simp only [List.singleton_inj, Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega

private lemma oddRightDownList_cons_two {p hi : ℕ} (hhi : 5 ≤ hi) :
    oddRightDownList p hi = (p, hi) :: (p, hi - 2) :: oddRightDownList p (hi - 4) := by
  have hk : (hi - 1) / 2 = (hi - 5) / 2 + 2 := by omega
  have hk4 : (hi - 4 - 1) / 2 = (hi - 5) / 2 := by omega
  rw [oddRightDownList, hk, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.range_succ_eq_map, List.map_cons, List.map_map, oddRightDownList, hk4]
  simp only [mul_zero, tsub_zero]
  refine congrArg (List.cons (p, hi)) (congrArg₂ List.cons rfl (List.map_congr_left fun i _ ↦ ?_))
  simp only [Function.comp_apply, Nat.succ_eq_add_one]; ext <;> omega

private lemma oddDiagList_snd_mod0 {m : ℕ} (hm : 12 ≤ m) (hmod : m % 4 = 0) :
    ((3, m - 3) :: ((List.range ((m - 12) / 4)).map fun i ↦ (5 + 2 * i, m - (5 + 2 * i))) ++
        [((m - 2) / 2, (m + 2) / 2)])[1]? = some (5, m - 5) := by
  by_cases hm12 : m = 12
  · subst hm12; decide
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m - 12) / 4 ≠ 0)
    simp [ht, List.range_succ_eq_map]

/-- Explicit named-endpoint concatenation theorem across all four residue classes modulo `4`
under the exact bounds `12 ≤ n`, `13 ≤ n`, `14 ≤ n`, `15 ≤ n` ensuring `(n - 6)/2 ≥ 3`,
`(n - 7)/2 ≥ 3`, `(n - 8)/2 ≥ 3`, and `(n - 9)/2 ≥ 3`. -/
theorem odd_complete_ordering_explicit (n : ℕ) :
    (12 ≤ n → n % 4 = 0 →
      let seg1 := (3, n - 3) ::
        ((List.range ((n - 12) / 4)).map fun i ↦ (5 + 2 * i, n - (5 + 2 * i))) ++
        [((n - 2) / 2, (n + 2) / 2)]
      let seg2 := ((n - 6) / 2, (n + 2) / 2) ::
        ((List.range ((n - 10) / 4)).map fun i ↦ ((n - 10) / 2 - 2 * i, (n + 2) / 2))
      let seg3 := (3, (n - 2) / 2) :: (3, (n - 6) / 2) :: oddRightDownList 3 ((n - 10) / 2)
      oddCompleteChain n = seg1 ++ seg2 ++ seg3 ∧
      ((seg1 ++ seg2 ++ seg3).map oddPairEnergy).IsChain (· > ·) ∧
      seg1[1]? = some (5, n - 5) ∧ seg2.getLast? = some (3, (n + 2) / 2) ∧
      seg3.getLast? = some (3, 3)) ∧
    (13 ≤ n → n % 4 = 1 →
      let seg1 := (3, n - 4) ::
        ((List.range ((n - 13) / 4)).map fun i ↦ (5 + 2 * i, n - 1 - (5 + 2 * i))) ++
        [((n - 3) / 2, (n + 1) / 2)]
      let seg2 := ((n - 7) / 2, (n + 1) / 2) ::
        ((List.range ((n - 11) / 4)).map fun i ↦ ((n - 11) / 2 - 2 * i, (n + 1) / 2))
      let seg3 := (3, (n - 3) / 2) :: (3, (n - 7) / 2) :: oddRightDownList 3 ((n - 11) / 2)
      oddCompleteChain n = seg1 ++ seg2 ++ seg3 ∧
      ((seg1 ++ seg2 ++ seg3).map oddPairEnergy).IsChain (· > ·) ∧
      seg1[1]? = some (5, n - 6) ∧ seg2.getLast? = some (3, (n + 1) / 2) ∧
      seg3.getLast? = some (3, 3)) ∧
    (14 ≤ n → n % 4 = 2 →
      let seg1 := (3, n - 3) :: (5, n - 5) ::
        ((List.range ((n - 14) / 4)).map fun i ↦ (7 + 2 * i, n - (7 + 2 * i))) ++
        [(n / 2, n / 2)]
      let seg2 := ((n - 4) / 2, n / 2) ::
        ((List.range ((n - 14) / 4)).map fun i ↦ ((n - 8) / 2 - 2 * i, n / 2)) ++
        [(3, n / 2)]
      let seg3 := (3, (n - 4) / 2) :: (3, (n - 8) / 2) :: oddRightDownList 3 ((n - 12) / 2)
      oddCompleteChain n = seg1 ++ seg2 ++ seg3 ∧
      ((seg1 ++ seg2 ++ seg3).map oddPairEnergy).IsChain (· > ·) ∧
      seg3.getLast? = some (3, 3)) ∧
    (15 ≤ n → n % 4 = 3 →
      let seg1 := (3, n - 4) :: (5, n - 6) ::
        ((List.range ((n - 15) / 4)).map fun i ↦ (7 + 2 * i, n - 1 - (7 + 2 * i))) ++
        [((n - 1) / 2, (n - 1) / 2)]
      let seg2 := ((n - 5) / 2, (n - 1) / 2) ::
        ((List.range ((n - 15) / 4)).map fun i ↦ ((n - 9) / 2 - 2 * i, (n - 1) / 2)) ++
        [(3, (n - 1) / 2)]
      let seg3 := (3, (n - 5) / 2) :: (3, (n - 9) / 2) :: oddRightDownList 3 ((n - 13) / 2)
      oddCompleteChain n = seg1 ++ seg2 ++ seg3 ∧
      ((seg1 ++ seg2 ++ seg3).map oddPairEnergy).IsChain (· > ·) ∧
      seg3.getLast? = some (3, 3)) := by
  refine ⟨fun hn hmod ↦ ?_, fun hn hmod ↦ ?_, fun hn hmod ↦ ?_, fun hn hmod ↦ ?_⟩
  · have hord := odd_complete_ordering (n := n) (by omega)
    have h3 := oddRightDownList_cons_two (p := 3) (hi := (n - 2) / 2) (by omega)
    rw [show (n - 2) / 2 - 2 = (n - 6) / 2 by omega,
      show (n - 2) / 2 - 4 = (n - 10) / 2 by omega] at h3
    have hlast2 := oddLeftDownList_getLast? (hi := (n - 6) / 2) (q := (n + 2) / 2)
      ⟨(n - 8) / 4, by omega⟩ (by omega)
    have hlast3 := oddRightDownList_getLast? (p := 3) (hi := (n - 2) / 2)
      ⟨(n - 4) / 4, by omega⟩ (by omega)
    rw [oddLeftDownList_cons_mod0 hn hmod] at hlast2; rw [h3] at hlast3
    have heq := hord.1.1 hmod
    rw [oddDiagList_cons_mod0 hn hmod, oddLeftDownList_cons_mod0 hn hmod, h3] at heq
    exact ⟨heq, heq ▸ hord.2.1, oddDiagList_snd_mod0 hn hmod, hlast2, hlast3⟩
  · have hord := odd_complete_ordering (n := n) (by omega)
    have h1 := oddDiagList_cons_mod0 (m := n - 1) (by omega) (by omega)
    have h2 := oddLeftDownList_cons_mod0 (m := n - 1) (by omega) (by omega)
    have h3 := oddRightDownList_cons_two (p := 3) (hi := (n - 3) / 2) (by omega)
    have hs := oddDiagList_snd_mod0 (m := n - 1) (by omega) (by omega)
    have hlast2 := oddLeftDownList_getLast? (hi := (n - 7) / 2) (q := (n + 1) / 2)
      ⟨(n - 9) / 4, by omega⟩ (by omega)
    have hlast3 := oddRightDownList_getLast? (p := 3) (hi := (n - 3) / 2)
      ⟨(n - 5) / 4, by omega⟩ (by omega)
    have hc : (n - 1 - 2) / 2 = (n - 3) / 2 := by omega
    have hd : (n - 1 + 2) / 2 = (n + 1) / 2 := by omega
    rw [show n - 1 - 3 = n - 4 by omega, show n - 1 - 12 = n - 13 by omega, hc, hd] at h1
    rw [show (n - 1 - 6) / 2 = (n - 7) / 2 by omega, hd, show n - 1 - 10 = n - 11 by omega] at h2
    rw [show (n - 3) / 2 - 2 = (n - 7) / 2 by omega,
      show (n - 3) / 2 - 4 = (n - 11) / 2 by omega] at h3
    rw [show n - 1 - 3 = n - 4 by omega, show n - 1 - 12 = n - 13 by omega, hc, hd,
      show n - 1 - 5 = n - 6 by omega] at hs
    rw [h2] at hlast2; rw [h3] at hlast3
    have heq := hord.1.2.1 hmod
    rw [h1, h2, h3] at heq
    exact ⟨heq, heq ▸ hord.2.1, hs, hlast2, hlast3⟩
  · have hord := odd_complete_ordering (n := n) (by omega)
    have h2 := oddLeftDownList_cons_last (hi := (n - 4) / 2) ⟨(n - 6) / 4, by omega⟩
      (q := n / 2) (by omega)
    have h3 := oddRightDownList_cons_two (p := 3) (hi := (n - 4) / 2) (by omega)
    have hlast3 := oddRightDownList_getLast? (p := 3) (hi := (n - 4) / 2)
      ⟨(n - 6) / 4, by omega⟩ (by omega)
    rw [show ((n - 4) / 2 - 5) / 2 = (n - 14) / 4 by omega,
      show (n - 4) / 2 - 2 = (n - 8) / 2 by omega] at h2
    rw [show (n - 4) / 2 - 2 = (n - 8) / 2 by omega,
      show (n - 4) / 2 - 4 = (n - 12) / 2 by omega] at h3
    rw [h3] at hlast3
    have heq := hord.1.2.2.1 hmod
    rw [oddDiagList_cons_mod2 hn hmod, h2, h3] at heq
    exact ⟨heq, heq ▸ hord.2.1, hlast3⟩
  · have hord := odd_complete_ordering (n := n) (by omega)
    have h1 := oddDiagList_cons_mod2 (m := n - 1) (by omega) (by omega)
    have h2 := oddLeftDownList_cons_last (hi := (n - 5) / 2) ⟨(n - 7) / 4, by omega⟩
      (q := (n - 1) / 2) (by omega)
    have h3 := oddRightDownList_cons_two (p := 3) (hi := (n - 5) / 2) (by omega)
    have hlast3 := oddRightDownList_getLast? (p := 3) (hi := (n - 5) / 2)
      ⟨(n - 7) / 4, by omega⟩ (by omega)
    have he : (n - 5) / 2 - 2 = (n - 9) / 2 := by omega
    rw [show n - 1 - 3 = n - 4 by omega, show n - 1 - 5 = n - 6 by omega,
      show n - 1 - 14 = n - 15 by omega] at h1
    rw [show ((n - 5) / 2 - 5) / 2 = (n - 15) / 4 by omega, he] at h2
    rw [he, show (n - 5) / 2 - 4 = (n - 13) / 2 by omega] at h3; rw [h3] at hlast3
    have heq := hord.1.2.2.2 hmod
    rw [h1, h2, h3] at heq
    exact ⟨heq, heq ▸ hord.2.1, hlast3⟩

/-- Membership characterization for `oddDiagList m` (`6 ≤ m`, `Even m`). -/
theorem mem_oddDiagList_iff {m p q : ℕ} (hm : 6 ≤ m) (he : Even m) :
    (p, q) ∈ oddDiagList m ↔ Odd p ∧ Odd q ∧ 3 ≤ p ∧ p ≤ q ∧ p + q = m := by
  simp only [oddDiagList, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; obtain ⟨k, rfl⟩ := he
    exact ⟨⟨i + 1, by omega⟩, ⟨k - i - 2, by omega⟩, by omega, by omega, by omega⟩
  · rintro ⟨⟨k, rfl⟩, _, hp3, hpq, hsum⟩; obtain ⟨t, rfl⟩ := he
    exact ⟨k - 1, by omega, by omega, by omega⟩

/-- Membership characterization for `oddLeftDownList hi q` (`Odd hi`). -/
theorem mem_oddLeftDownList_iff {hi q a b : ℕ} (hhi : Odd hi) :
    (a, b) ∈ oddLeftDownList hi q ↔ Odd a ∧ 3 ≤ a ∧ a ≤ hi ∧ b = q := by
  simp only [oddLeftDownList, List.mem_map, List.mem_range, Prod.mk.injEq]
  obtain ⟨t, rfl⟩ := hhi
  constructor
  · rintro ⟨i, hi_lt, rfl, rfl⟩; exact ⟨⟨t - i, by omega⟩, by omega, by omega, rfl⟩
  · rintro ⟨⟨s, rfl⟩, ha3, hahi, rfl⟩; exact ⟨t - s, by omega, by omega, rfl⟩

/-- Membership characterization for `oddRightDownList p hi` (`Odd hi`). -/
theorem mem_oddRightDownList_iff {p hi a b : ℕ} (hhi : Odd hi) :
    (a, b) ∈ oddRightDownList p hi ↔ a = p ∧ Odd b ∧ 3 ≤ b ∧ b ≤ hi := by
  simp only [oddRightDownList, List.mem_map, List.mem_range, Prod.mk.injEq]
  obtain ⟨t, rfl⟩ := hhi
  constructor
  · rintro ⟨i, hi_lt, rfl, rfl⟩; exact ⟨rfl, ⟨t - i, by omega⟩, by omega, by omega⟩
  · rintro ⟨rfl, ⟨s, rfl⟩, hb3, hbhi⟩; exact ⟨t - s, by omega, rfl, by omega⟩

private lemma mem_oddCompleteChainEven_iff {m p q : ℕ} (hm : 6 ≤ m) (he : Even m) :
    (p, q) ∈ oddCompleteChainEven m ↔
      Odd p ∧ Odd q ∧ 3 ≤ p ∧ p ≤ q ∧
        (p + q = m ∨
          (q = (if m % 4 = 0 then (m + 2) / 2 else m / 2) ∧
            p ≤ (if m % 4 = 0 then (m - 2) / 2 else m / 2)) ∨
          (p = 3 ∧ q ≤ (if m % 4 = 0 then (m + 2) / 2 else m / 2))) := by
  have h3_odd : Odd 3 := by decide
  have ⟨k, hk⟩ := he
  rw [oddCompleteChainEven]
  split_ifs with hmod
  · have hm1_odd : Odd ((m - 2) / 2) := ⟨(m - 4) / 4, by omega⟩
    have hm3_odd : Odd ((m - 6) / 2) := ⟨(m - 8) / 4, by omega⟩
    simp only [List.mem_append, mem_oddDiagList_iff hm he,
      mem_oddLeftDownList_iff hm3_odd, mem_oddRightDownList_iff hm1_odd]
    refine ⟨?_, ?_⟩
    · rintro ((⟨hp, hq, hp3, hpq, hsum⟩ | ⟨hp, hp3, hphi, rfl⟩) | ⟨rfl, hq, hq3, hqhi⟩)
      · exact ⟨hp, hq, hp3, hpq, Or.inl hsum⟩
      · exact ⟨hp, ⟨m / 4, by omega⟩, hp3, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
      · exact ⟨h3_odd, hq, by omega, hq3, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
    · rintro ⟨hp, hq, hp3, hpq, hsum | ⟨rfl, hpm⟩ | ⟨rfl, hqm⟩⟩
      · exact Or.inl (Or.inl ⟨hp, hq, hp3, hpq, hsum⟩)
      · by_cases htop : p = (m - 2) / 2
        · subst htop; exact Or.inl (Or.inl ⟨hp, hq, hp3, hpq, by omega⟩)
        · have ⟨a, ha⟩ := hp; exact Or.inl (Or.inr ⟨hp, hp3, by omega, rfl⟩)
      · by_cases htop : q = (m + 2) / 2
        · subst htop; by_cases hm8' : m = 8
          · subst hm8'; exact Or.inl (Or.inl ⟨hp, hq, hp3, hpq, by omega⟩)
          · exact Or.inl (Or.inr ⟨h3_odd, by omega, by omega, rfl⟩)
        · have ⟨b, hb⟩ := hq; exact Or.inr ⟨rfl, hq, hpq, by omega⟩
  · have hm_odd : Odd (m / 2) := ⟨(m - 2) / 4, by omega⟩
    have hm4_odd : Odd ((m - 4) / 2) := ⟨(m - 6) / 4, by omega⟩
    simp only [List.mem_append, mem_oddDiagList_iff hm he,
      mem_oddLeftDownList_iff hm4_odd, mem_oddRightDownList_iff hm4_odd]
    refine ⟨?_, ?_⟩
    · rintro ((⟨hp, hq, hp3, hpq, hsum⟩ | ⟨hp, hp3, hphi, rfl⟩) | ⟨rfl, hq, hq3, hqhi⟩)
      · exact ⟨hp, hq, hp3, hpq, Or.inl hsum⟩
      · exact ⟨hp, hm_odd, hp3, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
      · exact ⟨h3_odd, hq, by omega, hq3, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
    · rintro ⟨hp, hq, hp3, hpq, hsum | ⟨rfl, hpm⟩ | ⟨rfl, hqm⟩⟩
      · exact Or.inl (Or.inl ⟨hp, hq, hp3, hpq, hsum⟩)
      · by_cases htop : p = m / 2
        · subst htop; exact Or.inl (Or.inl ⟨hp, hq, hp3, hpq, by omega⟩)
        · have ⟨a, ha⟩ := hp; exact Or.inl (Or.inr ⟨hp, hp3, by omega, rfl⟩)
      · by_cases htop : q = m / 2
        · subst htop; by_cases hm6' : m = 6
          · subst hm6'; exact Or.inl (Or.inl ⟨hp, hq, hp3, hpq, by omega⟩)
          · exact Or.inl (Or.inr ⟨h3_odd, by omega, by omega, rfl⟩)
        · have ⟨b, hb⟩ := hq; exact Or.inr ⟨rfl, hq, hpq, by omega⟩

/-- Exact membership characterization of `oddCompleteChain n` for `6 ≤ n`. -/
theorem mem_oddCompleteChain_iff {n p q : ℕ} (hn : 6 ≤ n) :
    (p, q) ∈ oddCompleteChain n ↔
      Odd p ∧ Odd q ∧ 3 ≤ p ∧ p ≤ q ∧
        (p + q = 2 * (n / 2) ∨
          (q = oddMidSecond n ∧ p ≤ oddMidFirst n) ∨
          (p = 3 ∧ q ≤ oddMidSecond n)) := by
  simpa [oddCompleteChain, oddMidFirst, oddMidSecond] using
    mem_oddCompleteChainEven_iff (m := 2 * (n / 2)) (p := p) (q := q) (by omega) ⟨n / 2, by omega⟩

/-- Every odd pair `(p, q)` with `3 ≤ p ≤ q` and `p + q ≤ n` appears in the canonical decreasing
diagonal chain of order `p + q` (and in `oddCompleteChain (p + q)`), has its vertical lift
`(p, 2 * (n / 2) - p)` inside `oddCompleteChain n`, and is sandwiched in energy between the
endpoints `(3, 3)` and `(3, 2 * (n / 2) - 3)` of `oddCompleteChain n`. -/
theorem odd_pair_mem_diag_and_bounds {n p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : 3 ≤ p) (hpq_le : p ≤ q) (hsum_le : p + q ≤ n) :
    (p, q) ∈ oddDiagList (p + q) ∧
    (p, q) ∈ oddCompleteChain (p + q) ∧
    ((oddCompleteChain (p + q)).map oddPairEnergy).IsChain (· > ·) ∧
    (p, 2 * (n / 2) - p) ∈ oddCompleteChain n ∧
    oddPairEnergy (3, 3) ≤ oddPairEnergy (p, q) ∧
    oddPairEnergy (p, q) ≤ oddPairEnergy (p, 2 * (n / 2) - p) ∧
    oddPairEnergy (p, 2 * (n / 2) - p) ≤ oddPairEnergy (3, 2 * (n / 2) - 3) := by
  have ⟨a, ha⟩ := hp
  have ⟨b, hb⟩ := hq
  have he_pq : Even (p + q) := ⟨a + b + 1, by omega⟩
  have hpq6 : 6 ≤ p + q := by omega
  have hn6 : 6 ≤ n := hpq6.trans hsum_le
  have hm_even : Even (2 * (n / 2)) := ⟨n / 2, by omega⟩
  have hmp_odd : Odd (2 * (n / 2) - p) := ⟨n / 2 - a - 1, by omega⟩
  have h3_odd : Odd 3 := by decide
  refine ⟨(mem_oddDiagList_iff hpq6 he_pq).mpr ⟨hp, hq, hp3, hpq_le, rfl⟩,
    (mem_oddCompleteChain_iff hpq6).mpr ⟨hp, hq, hp3, hpq_le, Or.inl (by omega)⟩,
    oddCompleteChain_isChain hpq6,
    (mem_oddCompleteChain_iff hn6).mpr ⟨hp, hmp_odd, hp3, by omega, Or.inl (by omega)⟩,
    ?_, ?_, ?_⟩
  · simp only [oddPairEnergy_pair]
    linarith [posCycleEnergy_odd_mono h3_odd hp (by omega) hp3,
      posCycleEnergy_odd_mono h3_odd hq (by omega) (hp3.trans hpq_le)]
  · simp only [oddPairEnergy_pair]
    linarith [posCycleEnergy_odd_mono hq hmp_odd (by omega) (by omega)]
  · simpa only [oddPairEnergy_pair] using
      odd_pair_le_three_sub_three (n := 2 * (n / 2)) (by omega) hm_even hp (by omega) (by omega)

end Section32

end Papers.arxiv_2004_04032
