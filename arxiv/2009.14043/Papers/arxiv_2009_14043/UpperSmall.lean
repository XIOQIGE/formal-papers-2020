module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Boeckenhauer, Elisabet
   Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith, "Online Simple Knapsack
   with Reservation Costs", arXiv:2009.14043, https://arxiv.org/abs/2009.14043. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_14043.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Upper Bound for Small Reservation Costs (`0 < α < √2 - 1`)

This module formalizes Section 2.1 (Algorithm 1, `alg:alphatinyupperb`, and Theorem 1,
`thm:ubtiny`) of Boeckenhauer, Burjons, Frei, Hromkovic, Lotze, and Rossmanith, *Online Simple
Knapsack with Reservation Costs* (`arXiv:2009.14043`).

## Main definitions

* `tinyRatio`: the target competitive ratio `max ((1 + √(5 - 4α)) / (2(1 - α))) 2`.
* `tinyMu`: the reservation size threshold `μ = 1 / (ρ (1 - α))`.
* `algTiny`: Algorithm 1 (`alg:alphatinyupperb`), which reserves items while
  `x_k + R(1 - α) < 1 / ρ`, stops and packs optimally if `x_k + R ≤ 1`, if all reserved items
  have size `≤ 1 - μ`, or if `POPT({x_k} ∪ R_s) - Rα ≥ 1 / ρ`, and otherwise rejects `x_k`.

## Main results

* `algTiny_competitive`: Algorithm 1 achieves competitive ratio `tinyRatio α` for all
  `0 < α < 1` (in particular for `0 < α ≤ √2 - 1`).
* `thm_ubtiny`: Theorem 1 (`thm:ubtiny`) for `0 < α < √2 - 1`.
-/

public section

namespace Papers.arxiv_2009_14043

/-! ### Target Competitive Ratio and Algebraic Properties -/

/-- Target competitive ratio `ρ(α) = max { (1 + √(5 - 4α)) / (2(1 - α)), 2 }` of Algorithm 1. -/
noncomputable def tinyRatio (α : ℝ) : ℝ :=
  max ((1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α))) 2

/-- Reservation threshold `μ(α) = 1 / (ρ(α) * (1 - α))` of Algorithm 1. -/
noncomputable def tinyMu (α : ℝ) : ℝ :=
  1 / (tinyRatio α * (1 - α))

/-- `tinyRatio α ≥ 2` for every `α`. -/
theorem two_le_tinyRatio (α : ℝ) : 2 ≤ tinyRatio α :=
  le_max_right _ _

/-- `tinyRatio α > 0` for every `α`. -/
theorem tinyRatio_pos (α : ℝ) : 0 < tinyRatio α :=
  lt_of_lt_of_le (by norm_num) (two_le_tinyRatio α)

/-- Lower bound `tinyRatio α ≥ (1 + √(5 - 4α)) / (2(1 - α))`. -/
theorem quadRoot_le_tinyRatio (α : ℝ) :
    (1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α)) ≤ tinyRatio α :=
  le_max_left _ _

/-- For `α < 1`, we have `1 < tinyRatio α * (1 - α)`. -/
theorem one_lt_tinyRatio_mul_one_sub {α : ℝ} (hα1 : α < 1) :
    1 < tinyRatio α * (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsq : 1 < Real.sqrt (5 - 4 * α) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hq : 1 < (1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α)) * (1 - α) := by
    have : (1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α)) * (1 - α) =
        (1 + Real.sqrt (5 - 4 * α)) / 2 := by
      field_simp [ne_of_gt h1α]
    rw [this]
    linarith
  exact lt_of_lt_of_le hq (mul_le_mul_of_nonneg_right (quadRoot_le_tinyRatio α) h1α.le)

/-- For `α < 1`, `0 < tinyMu α`. -/
theorem tinyMu_pos {α : ℝ} (hα1 : α < 1) : 0 < tinyMu α := by
  unfold tinyMu
  exact div_pos one_pos (lt_trans zero_lt_one (one_lt_tinyRatio_mul_one_sub hα1))

/-- For `α < 1`, `tinyMu α < 1`. -/
theorem tinyMu_lt_one {α : ℝ} (hα1 : α < 1) : tinyMu α < 1 := by
  unfold tinyMu
  have hpos : 0 < tinyRatio α * (1 - α) := lt_trans zero_lt_one (one_lt_tinyRatio_mul_one_sub hα1)
  rw [div_lt_one hpos]
  exact one_lt_tinyRatio_mul_one_sub hα1

/-- Key quadratic inequality: `(1 - α) * ρ^2 - ρ ≥ 1` for `α < 1`. -/
theorem one_le_tinyRatio_quad {α : ℝ} (hα1 : α < 1) :
    1 ≤ (1 - α) * tinyRatio α ^ 2 - tinyRatio α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h5 : 0 ≤ 5 - 4 * α := by linarith
  have hsq : Real.sqrt (5 - 4 * α) ^ 2 = 5 - 4 * α := Real.sq_sqrt h5
  unfold tinyRatio
  rcases le_total ((1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α))) 2 with hle | hge
  · rw [max_eq_right hle]
    have h1 : 1 + Real.sqrt (5 - 4 * α) ≤ 4 * (1 - α) := by
      have := (div_le_iff₀ (by linarith : 0 < 2 * (1 - α))).mp hle
      linarith
    have h2 : Real.sqrt (5 - 4 * α) ≤ 3 - 4 * α := by linarith
    have h3 : 0 ≤ 3 - 4 * α := le_trans (Real.sqrt_nonneg _) h2
    have h4 : 5 - 4 * α ≤ (3 - 4 * α) ^ 2 := by
      rw [← hsq]
      nlinarith [Real.sqrt_nonneg (5 - 4 * α)]
    have hα_le : α ≤ 1 / 4 := by nlinarith
    nlinarith
  · rw [max_eq_left hge]
    set s := Real.sqrt (5 - 4 * α)
    have hne : (1 - α) ≠ 0 := ne_of_gt h1α
    have heq : (1 - α) * ((1 + s) / (2 * (1 - α))) ^ 2 - (1 + s) / (2 * (1 - α)) = 1 := by
      field_simp [hne]
      nlinarith [hsq]
    linarith

/-- Two-item threshold inequality (`main.tex:538-547`): `(1 - μ) * (2 - α) ≥ 1 / ρ` for
`α < 1`. This guarantees that at most one item of size `≥ 1 - μ` is ever reserved. -/
theorem inv_tinyRatio_le_two_large {α : ℝ} (hα1 : α < 1) :
    1 / tinyRatio α ≤ (1 - tinyMu α) * (2 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hρ : 0 < tinyRatio α := tinyRatio_pos α
  have h5 : 0 ≤ 5 - 4 * α := by linarith
  have hsq : Real.sqrt (5 - 4 * α) ^ 2 = 5 - 4 * α := Real.sq_sqrt h5
  have hmul : 0 < tinyRatio α * (1 - α) := mul_pos hρ h1α
  suffices h : 3 - 2 * α ≤ tinyRatio α * (1 - α) * (2 - α) by
    have hmu_eq : 1 - tinyMu α = (tinyRatio α * (1 - α) - 1) / (tinyRatio α * (1 - α)) := by
      unfold tinyMu
      field_simp [ne_of_gt hmul]
    rw [hmu_eq, div_le_iff₀ hρ]
    have hrhs : (tinyRatio α * (1 - α) - 1) / (tinyRatio α * (1 - α)) * (2 - α) * tinyRatio α =
        (tinyRatio α * (1 - α) - 1) * (2 - α) / (1 - α) := by
      field_simp [ne_of_gt hρ, ne_of_gt h1α]
    rw [hrhs, le_div_iff₀ h1α]
    linarith
  have hroot : 3 - 2 * α ≤
      ((1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α))) * (1 - α) * (2 - α) := by
    have hsimp : ((1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α))) * (1 - α) * (2 - α) =
        (1 + Real.sqrt (5 - 4 * α)) * (2 - α) / 2 := by
      field_simp [ne_of_gt h1α]
    rw [hsimp, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hkey : (4 - 3 * α) ^ 2 ≤ ((2 - α) * Real.sqrt (5 - 4 * α)) ^ 2 := by
      have : ((2 - α) * Real.sqrt (5 - 4 * α)) ^ 2 - (4 - 3 * α) ^ 2 = 4 * (1 - α) ^ 3 := by
        rw [mul_pow, hsq]
        ring
      have hcube : 0 ≤ 4 * (1 - α) ^ 3 := by positivity
      linarith
    have hpos_r : 0 ≤ (2 - α) * Real.sqrt (5 - 4 * α) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hle_abs : 4 - 3 * α ≤ (2 - α) * Real.sqrt (5 - 4 * α) := by
      nlinarith
    linarith
  have h2α : 0 ≤ (1 - α) * (2 - α) := by nlinarith
  calc 3 - 2 * α ≤ ((1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α))) * ((1 - α) * (2 - α)) := by
        linarith
    _ ≤ tinyRatio α * ((1 - α) * (2 - α)) :=
        mul_le_mul_of_nonneg_right (quadRoot_le_tinyRatio α) h2α
    _ = tinyRatio α * (1 - α) * (2 - α) := by ring

/-- Exact value of `tinyRatio α` on `α ≤ 1/4` is `2`. -/
theorem tinyRatio_eq_two {α : ℝ} (hα1 : α < 1) (hα : α ≤ 1 / 4) : tinyRatio α = 2 := by
  unfold tinyRatio
  apply max_eq_right
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [div_le_iff₀ (by linarith : 0 < 2 * (1 - α))]
  have h5 : 0 ≤ 5 - 4 * α := by linarith
  have hsq : Real.sqrt (5 - 4 * α) ^ 2 = 5 - 4 * α := Real.sq_sqrt h5
  have hbound : Real.sqrt (5 - 4 * α) ≤ 3 - 4 * α := by
    have : 5 - 4 * α ≤ (3 - 4 * α) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (5 - 4 * α)]
  linarith

/-- Exact value of `tinyRatio α` on `1/4 ≤ α < 1` is `(1 + √(5 - 4α)) / (2(1 - α))`. -/
theorem tinyRatio_eq_quad {α : ℝ} (hα : 1 / 4 ≤ α) (hα1 : α < 1) :
    tinyRatio α = (1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α)) := by
  unfold tinyRatio
  apply max_eq_left
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [le_div_iff₀ (by linarith : 0 < 2 * (1 - α))]
  have h5 : 0 ≤ 5 - 4 * α := by linarith
  have hsq : Real.sqrt (5 - 4 * α) ^ 2 = 5 - 4 * α := Real.sq_sqrt h5
  have hbound : 3 - 4 * α ≤ Real.sqrt (5 - 4 * α) := by
    by_cases h3 : 3 - 4 * α ≤ 0
    · exact h3.trans (Real.sqrt_nonneg _)
    · push Not at h3
      have : (3 - 4 * α) ^ 2 ≤ 5 - 4 * α := by nlinarith
      nlinarith [Real.sqrt_nonneg (5 - 4 * α)]
  linarith

/-! ### Algorithm 1 (`alg:alphatinyupperb`) -/

/-- Single step of Algorithm 1 (`alg:alphatinyupperb`) given current state `(res, stopped)` and
arriving item `x`, returning `(action, nextState)`. -/
noncomputable def tinyStep (α : ℝ) (st : List ℝ × Bool) (x : ℝ) : Action × (List ℝ × Bool) := by
  classical
  exact if st.2 then
    (.reject, (st.1, true))
  else if x + st.1.sum * (1 - α) < 1 / tinyRatio α then
    (.reserve, (st.1 ++ [x], false))
  else if x + st.1.sum ≤ 1 ∨ (∀ y ∈ st.1, y ≤ 1 - tinyMu α) ∨
      1 / tinyRatio α ≤ optGain (st.1 ++ [x]) - st.1.sum * α then
    if triggerPackLast (st.1 ++ [x]) then (.pack, (st.1, true))
    else (.reject, (st.1, true))
  else
    (.reject, (st.1, false))

/-- State `(reservedItems, stopped)` of Algorithm 1 after processing prefix `hist`. -/
noncomputable def tinyRun (α : ℝ) (hist : List ℝ) : List ℝ × Bool :=
  hist.foldl (fun st x => (tinyStep α st x).2) ([], false)

/-- Online decision rule of Algorithm 1. -/
noncomputable def tinyDecide (α : ℝ) (hist : List ℝ) (x : ℝ) : Action :=
  (tinyStep α (tinyRun α hist) x).1

private theorem tinyRun_nil (α : ℝ) : tinyRun α [] = ([], false) := rfl

private theorem tinyRun_append_singleton (α : ℝ) (hist : List ℝ) (x : ℝ) :
    tinyRun α (hist ++ [x]) = (tinyStep α (tinyRun α hist) x).2 := by
  simp [tinyRun, List.foldl_append]

private theorem tinyStep_stopped_mono (α : ℝ) (st : List ℝ × Bool) (x : ℝ) (h : st.2 = true) :
    (tinyStep α st x).1 = .reject ∧ (tinyStep α st x).2 = (st.1, true) := by
  unfold tinyStep
  simp [h]

private theorem tinyRun_stopped_mono (α : ℝ) (hist : List ℝ) (rest : List ℝ)
    (h : (tinyRun α hist).2 = true) :
    (tinyRun α (hist ++ rest)).2 = true ∧
    (tinyRun α (hist ++ rest)).1 = (tinyRun α hist).1 := by
  induction rest using List.reverseRecOn with
  | nil => simp [h]
  | append_singleton l y ih =>
    rw [← List.append_assoc, tinyRun_append_singleton]
    have hstep := tinyStep_stopped_mono α (tinyRun α (hist ++ l)) y ih.1
    rw [hstep.2]
    exact ⟨rfl, ih.2⟩

private theorem tinyStep_pack_sets_stopped (α : ℝ) (st : List ℝ × Bool) (x : ℝ)
    (h : (tinyStep α st x).1 = .pack) :
    st.2 = false ∧ (tinyStep α st x).2.2 = true := by
  unfold tinyStep at h ⊢
  by_cases hs : st.2 = true
  · simp [hs] at h
  · have hsf : st.2 = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split_ifs at h ⊢; simp_all

/-- At most one item is ever permanently packed by `tinyDecide`, so capacity validity holds. -/
theorem tinyDecide_pack_valid (α : ℝ) (xs : List ℝ) (hxs : ValidInstance xs) :
    (∑ i ∈ Finset.univ.filter
      (fun i : Fin xs.length => tinyDecide α (xs.take i) xs[i] = .pack), xs[i]) ≤ 1 := by
  classical
  set P := Finset.univ.filter (fun i : Fin xs.length => tinyDecide α (xs.take i) xs[i] = .pack)
  have hsub : ∀ i ∈ P, ∀ j ∈ P, i = j := by
    intro i hi j hj
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    have haux : ∀ a b : Fin xs.length,
        tinyDecide α (xs.take a) xs[a] = .pack →
        tinyDecide α (xs.take b) xs[b] = .pack → a < b → False := by
      intro a b ha hb hab
      have hst_a := (tinyStep_pack_sets_stopped α (tinyRun α (xs.take a)) xs[a] ha).2
      have hrun_a1 : (tinyRun α (xs.take (a.val + 1))).2 = true := by
        rw [List.take_succ_eq_append_getElem a.isLt, tinyRun_append_singleton]
        exact hst_a
      have hsplit : xs.take b.val = xs.take (a.val + 1) ++ (xs.take b.val).drop (a.val + 1) :=
        (List.take_append_drop (a.val + 1) (xs.take b.val)).symm.trans (by
          rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hab)])
      have hrun_b : (tinyRun α (xs.take b.val)).2 = true := by
        rw [hsplit]
        exact (tinyRun_stopped_mono α _ _ hrun_a1).1
      have hrej := (tinyStep_stopped_mono α (tinyRun α (xs.take b.val)) xs[b] hrun_b).1
      exact Action.noConfusion (hrej.symm.trans hb)
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact haux i j hi hj hij
    · exact haux j i hj hi hji
  rcases P.eq_empty_or_nonempty with hP | ⟨i, hi⟩
  · simp [hP]
  · have hPeq : P = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => hsub j hj i hi, fun h => h ▸ hi⟩
    rw [hPeq, Finset.sum_singleton]
    exact hxs.getElem_le_one i

/-- Algorithm 1 (`alg:alphatinyupperb`) packaged as a deterministic `OnlineAlgorithm`. -/
noncomputable def algTiny (α : ℝ) : OnlineAlgorithm :=
  OnlineAlgorithm.withOptimalFinal (tinyDecide α) (tinyDecide_pack_valid α)

private theorem algTiny_action (α : ℝ) (xs : List ℝ) (i : Fin xs.length) :
    (algTiny α).action xs i = (tinyStep α (tinyRun α (xs.take i.val)) xs[i]).1 :=
  OnlineAlgorithm.action_withOptimalFinal (tinyDecide α) (tinyDecide_pack_valid α) xs i

private theorem algTiny_le_finalPick {α : ℝ} {xs : List ℝ} (hxs : ValidInstance xs)
    {S : Finset (Fin xs.length)}
    (hS_sub : S ⊆ (algTiny α).reservedIndices xs)
    (hS_fit : (algTiny α).packedSum xs + packingSum xs S ≤ 1) :
    packingSum xs S ≤ packingSum xs ((algTiny α).finalPick xs) :=
  OnlineAlgorithm.le_finalPick_withOptimalFinal
    (tinyDecide α) (tinyDecide_pack_valid α) hxs hS_sub hS_fit

/-! ### State Invariants and Correspondence with Reserved Indices -/

/-- Reserved indices of `xs` strictly before position `m`. -/
private noncomputable def tinyResBefore (α : ℝ) (xs : List ℝ) (m : ℕ) : Finset (Fin xs.length) :=
  Finset.univ.filter (fun i : Fin xs.length => i.val < m ∧ (algTiny α).action xs i = .reserve)

/-- Structural correspondence between `tinyRun α (xs.take m)` and `tinyResBefore α xs m`. -/
private theorem tinyRun_res_list (α : ℝ) (xs : List ℝ) (m : ℕ) (hm : m ≤ xs.length) :
    ∃ l : List (Fin xs.length),
      l.Nodup ∧
      (∀ i : Fin xs.length, i ∈ l ↔ i ∈ tinyResBefore α xs m) ∧
      (tinyRun α (xs.take m)).1 = l.map (fun i => xs[i]) := by
  induction m with
  | zero =>
    refine ⟨[], List.nodup_nil, ?_, rfl⟩
    intro i; simp [tinyResBefore]
  | succ m' ih =>
    obtain ⟨l, hnodup, hmem, hmap⟩ := ih (Nat.le_of_succ_le hm)
    let idx : Fin xs.length := ⟨m', hm⟩
    have htk : xs.take (m' + 1) = xs.take m' ++ [xs[idx]] := List.take_succ_eq_append_getElem hm
    rw [htk, tinyRun_append_singleton]
    have hidx_not_l : idx ∉ l := by
      intro hmem_idx
      have := (hmem idx).mp hmem_idx
      simp only [tinyResBefore, Finset.mem_filter, Finset.mem_univ, true_and, idx] at this
      exact Nat.lt_irrefl m' this.1
    by_cases hres : (algTiny α).action xs idx = .reserve
    · have hact : (tinyStep α (tinyRun α (xs.take m')) xs[idx]).1 = .reserve := by
        simpa [algTiny_action] using hres
      have hstep_eq : (tinyStep α (tinyRun α (xs.take m')) xs[idx]).2 =
          ((tinyRun α (xs.take m')).1 ++ [xs[idx]], false) := by
        unfold tinyStep at hact ⊢
        split_ifs at hact ⊢; simp_all
      refine ⟨l ++ [idx], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton idx, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact hidx_not_l ha
      · intro i
        simp only [List.mem_append, List.mem_singleton, hmem, tinyResBefore,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · exact ⟨Nat.lt_succ_self m', hres⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact Or.inl ⟨hlt, h2⟩
          · exact Or.inr (Fin.ext heq)
      · rw [hstep_eq, List.map_append, List.map_singleton, hmap]
    · have hact : (tinyStep α (tinyRun α (xs.take m')) xs[idx]).1 ≠ .reserve := by
        simpa [algTiny_action] using hres
      have hstep_fst : (tinyStep α (tinyRun α (xs.take m')) xs[idx]).2.1 =
          (tinyRun α (xs.take m')).1 := by
        unfold tinyStep at hact ⊢
        split_ifs at hact ⊢ <;> simp_all
      refine ⟨l, hnodup, ?_, ?_⟩
      · intro i
        simp only [hmem, tinyResBefore, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact ⟨hlt, h2⟩
          · have : i = idx := Fin.ext heq
            subst this
            exact absurd h2 hres
      · rw [hstep_fst, hmap]

private theorem tinyRun_sum_eq_packingSum (α : ℝ) (xs : List ℝ) (m : ℕ) (hm : m ≤ xs.length) :
    (tinyRun α (xs.take m)).1.sum = packingSum xs (tinyResBefore α xs m) := by
  obtain ⟨l, hnodup, hmem, hmap⟩ := tinyRun_res_list α xs m hm
  rw [hmap]
  have hfin : l.toFinset = tinyResBefore α xs m := by
    ext i; simp [List.mem_toFinset, hmem]
  rw [← hfin, packingSum_eq_sum, ← List.sum_toFinset _ hnodup]

private theorem tinyRun_mem_iff (α : ℝ) (xs : List ℝ) (m : ℕ) (hm : m ≤ xs.length) (y : ℝ) :
    y ∈ (tinyRun α (xs.take m)).1 ↔ ∃ i ∈ tinyResBefore α xs m, xs[i] = y := by
  obtain ⟨l, _, hmem, hmap⟩ := tinyRun_res_list α xs m hm
  rw [hmap, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, (hmem i).mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, (hmem i).mpr hi, rfl⟩

/-- Any valid packing drawn from `{k} ∪ tinyResBefore α xs k` is bounded by
`optGain ((tinyRun α (xs.take k)).1 ++ [xs[k]])`. -/
private theorem packingSum_le_optGain_tinyRun (α : ℝ) (xs : List ℝ) (k : Fin xs.length)
    {S : Finset (Fin xs.length)} (hS_sub : S ⊆ insert k (tinyResBefore α xs k.val))
    (hS_fit : packingSum xs S ≤ 1) :
    packingSum xs S ≤ optGain ((tinyRun α (xs.take k.val)).1 ++ [xs[k]]) := by
  classical
  obtain ⟨l, hnodup, hmem, hmap⟩ := tinyRun_res_list α xs k.val (le_of_lt k.isLt)
  have hk_not_l : k ∉ l := by
    intro hmk
    have := (hmem k).mp hmk
    simp only [tinyResBefore, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Nat.lt_irrefl k.val this.1
  let L : List (Fin xs.length) := l ++ [k]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton k, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb; subst hab
    exact hk_not_l ha
  have hL_map : (tinyRun α (xs.take k.val)).1 ++ [xs[k]] = L.map (fun i => xs[i]) := by
    simp [L, hmap]
  have hL_mem : ∀ i ∈ S, i ∈ L := by
    intro i hi
    rcases Finset.mem_insert.mp (hS_sub hi) with rfl | hr
    · simp [L]
    · exact List.mem_append_left _ ((hmem i).mpr hr)
  rw [hL_map]
  let idxOf (i : Fin xs.length) (hi : i ∈ L) : Fin (L.map (fun j => xs[j])).length :=
    ⟨L.idxOf i, by rw [List.length_map]; exact List.idxOf_lt_length_iff.mpr hi⟩
  let T : Finset (Fin (L.map (fun j => xs[j])).length) :=
    S.attach.image (fun x => idxOf x.1 (hL_mem x.1 x.2))
  have hsumT : packingSum (L.map (fun j => xs[j])) T = packingSum xs S := by
    rw [packingSum_eq_sum, packingSum_eq_sum]
    refine Finset.sum_bij (fun a _ => L[a.val]'(by simpa [List.length_map] using a.isLt))
      ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp ha
      simpa [idxOf] using hi
    · intro a _ b _ hab
      apply Fin.ext
      exact hL_nodup.getElem_inj_iff.mp hab
    · intro i hi
      refine ⟨idxOf i (hL_mem i hi), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
      · simp [idxOf]
    · intro a _
      simp
  rw [← hsumT]
  exact le_optGain (hsumT.le.trans hS_fit)

/-- Invariant of Algorithm 1: at every prefix `m ≤ xs.length`, the reserved sum satisfies
`R * (1 - α) < 1 / ρ` (hence `R < μ`). -/
private theorem tinyRun_sum_mul_lt {α : ℝ} (hα0 : 0 ≤ α)
    {xs : List ℝ} (hxs : ValidInstance xs) (m : ℕ) (hm : m ≤ xs.length) :
    (tinyRun α (xs.take m)).1.sum * (1 - α) < 1 / tinyRatio α := by
  have hρ : 0 < tinyRatio α := tinyRatio_pos α
  induction m with
  | zero =>
    simp [tinyRun_nil, hρ]
  | succ m' ih =>
    rw [List.take_succ_eq_append_getElem hm, tinyRun_append_singleton]
    have hih := ih (Nat.le_of_succ_le hm)
    have hx0 : 0 ≤ xs[m']'hm := hxs.getElem_nonneg ⟨m', hm⟩
    unfold tinyStep
    split_ifs with hs hres
    · exact hih
    · simp only [List.sum_append, List.sum_singleton]
      nlinarith
    · exact hih
    · exact hih
    · exact hih

/-- Second invariant of Algorithm 1: at most ONE reserved item has size `≥ 1 - μ`. -/
private theorem tinyRun_at_most_one_large {α : ℝ} (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs)
    {i j : Fin xs.length}
    (hi : (algTiny α).action xs i = .reserve) (hj : (algTiny α).action xs j = .reserve)
    (hi_big : 1 - tinyMu α ≤ xs[i]) (hj_big : 1 - tinyMu α ≤ xs[j]) : i = j := by
  by_contra hne
  have haux : ∀ a b : Fin xs.length,
      (algTiny α).action xs a = .reserve → (algTiny α).action xs b = .reserve →
      1 - tinyMu α ≤ xs[a] → 1 - tinyMu α ≤ xs[b] → a < b → False := by
    intro a b ha hb ha_big hb_big hab
    have ha_in : a ∈ tinyResBefore α xs b.val := by
      simp [tinyResBefore, hab, ha]
    have hR_ge : xs[a] ≤ (tinyRun α (xs.take b.val)).1.sum := by
      rw [tinyRun_sum_eq_packingSum α xs b.val (le_of_lt b.isLt)]
      have hsing : packingSum xs {a} ≤ packingSum xs (tinyResBefore α xs b.val) :=
        packingSum_le_of_subset hxs (Finset.singleton_subset_iff.mpr ha_in)
      simpa using hsing
    have hb_lt : xs[b] + (tinyRun α (xs.take b.val)).1.sum * (1 - α) < 1 / tinyRatio α := by
      have hact : (tinyStep α (tinyRun α (xs.take b.val)) xs[b]).1 = .reserve := by
        simpa [algTiny_action] using hb
      unfold tinyStep at hact
      split_ifs at hact with hs hlt
      exact hlt
    have htwo := inv_tinyRatio_le_two_large hα1
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    nlinarith
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact haux i j hi hj hi_big hj_big hij
  · exact haux j i hj hi hj_big hi_big hji

/-! ### Proof of Theorem 1 (`thm:ubtiny`) -/

/-- Helper: when Algorithm 1 stops at first index `k`, its final packed sum is at least
`optGain ((tinyRun α (xs.take k)).1 ++ [xs[k]])`. -/
private theorem algTiny_stopped_finalPackedSum_ge {α : ℝ} {xs : List ℝ} (hxs : ValidInstance xs)
    {k : Fin xs.length}
    (hres_eq : (algTiny α).reservedIndices xs = tinyResBefore α xs k.val)
    (hact_lt_not_pack : ∀ i : Fin xs.length, i < k → (algTiny α).action xs i ≠ .pack)
    (hact_gt : ∀ i : Fin xs.length, k < i → (algTiny α).action xs i = .reject)
    (hact_k_pack : triggerPackLast ((tinyRun α (xs.take k.val)).1 ++ [xs[k]]) →
      (algTiny α).action xs k = .pack)
    (hact_k_rej : ¬ triggerPackLast ((tinyRun α (xs.take k.val)).1 ++ [xs[k]]) →
      (algTiny α).action xs k = .reject) :
    optGain ((tinyRun α (xs.take k.val)).1 ++ [xs[k]]) ≤ (algTiny α).finalPackedSum xs := by
  classical
  obtain ⟨l, hnodup, hmem, hmap⟩ := tinyRun_res_list α xs k.val (le_of_lt k.isLt)
  have hk_not_l : k ∉ l := by
    intro hmk
    have := (hmem k).mp hmk
    simp only [tinyResBefore, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Nat.lt_irrefl k.val this.1
  let L : List (Fin xs.length) := l ++ [k]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton k, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb; subst hab
    exact hk_not_l ha
  have hL_map : (tinyRun α (xs.take k.val)).1 ++ [xs[k]] = L.map (fun i => xs[i]) := by
    simp [L, hmap]
  rw [hL_map] at hact_k_pack hact_k_rej ⊢
  let ys := L.map (fun i => xs[i])
  have hys_len : ys.length = l.length + 1 := by simp [ys, L]
  let emb : Fin ys.length ↪ Fin xs.length :=
    ⟨fun j => L[j.val]'(by have := j.isLt; simp only [ys, List.length_map] at this; exact this),
      fun a b h => Fin.ext (hL_nodup.getElem_inj_iff.mp h)⟩
  have hemb_get : ∀ j : Fin ys.length, xs[emb j] = ys[j] := by
    intro j
    simp only [emb, ys, Fin.getElem_fin, Function.Embedding.coeFn_mk, List.getElem_map]
  by_cases hpl : triggerPackLast ys
  · have hp_eq : (algTiny α).packedIndices xs = {k} := by
      ext i
      rw [OnlineAlgorithm.mem_packedIndices, Finset.mem_singleton]
      constructor
      · intro hi
        rcases lt_trichotomy i k with hik | rfl | hki
        · exact absurd hi (hact_lt_not_pack i hik)
        · rfl
        · rw [hact_gt i hki] at hi; exact Action.noConfusion hi
      · rintro rfl; exact hact_k_pack hpl
    obtain ⟨S, ⟨hpos, hlast_mem⟩, hSle, hSeq⟩ := triggerPackLast_iff.mp hpl
    let lastIdx : Fin ys.length := ⟨ys.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
    have hlast_val : lastIdx.val = l.length := by simp only [lastIdx]; omega
    have hlast_emb : emb lastIdx = k := by
      change L[lastIdx.val]'(by simp [L, hlast_val]) = k
      simp only [L, hlast_val, List.getElem_append_right (le_refl l.length),
        Nat.sub_self, List.getElem_singleton]
    let Rpick : Finset (Fin xs.length) := (S.erase lastIdx).map emb
    have hRpick_sub : Rpick ⊆ (algTiny α).reservedIndices xs := by
      rw [hres_eq]
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hj_ne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
      have hj_lt_l : j.val < l.length := by
        have h1 : j.val < l.length + 1 := hys_len ▸ j.isLt
        have h2 : j.val ≠ l.length := fun heq => hj_ne (Fin.ext (heq.trans hlast_val.symm))
        omega
      have hmem_l : emb j ∈ l := by
        change L[j.val]'(by simp [L]; omega) ∈ l
        simp only [L, List.getElem_append_left hj_lt_l]
        exact List.getElem_mem hj_lt_l
      exact (hmem (emb j)).mp hmem_l
    have hsum_split : xs[k] + packingSum xs Rpick = packingSum ys S := by
      have h1 : packingSum xs Rpick = packingSum ys (S.erase lastIdx) := by
        rw [packingSum_eq_sum, packingSum_eq_sum]
        simp only [Rpick, Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ => hemb_get j
      have hlast_get : ys[lastIdx] = xs[k] := by
        rw [← hemb_get lastIdx]
        simp only [hlast_emb]
      rw [h1, ← hlast_get]
      exact add_packingSum_erase ys hlast_mem
    have hp_sum : (algTiny α).packedSum xs = xs[k] := by
      rw [OnlineAlgorithm.packedSum_eq, hp_eq, packingSum_singleton]
    have hfit : (algTiny α).packedSum xs + packingSum xs Rpick ≤ 1 := by
      rw [hp_sum, hsum_split]; exact hSle
    have hle_pick := algTiny_le_finalPick hxs hRpick_sub hfit
    rw [OnlineAlgorithm.finalPackedSum_eq, ← hSeq, ← hsum_split, hp_sum]
    linarith
  · have hp_eq : (algTiny α).packedIndices xs = ∅ := by
      ext i
      rw [OnlineAlgorithm.mem_packedIndices]
      simp only [Finset.notMem_empty, iff_false]
      rcases lt_trichotomy i k with hik | rfl | hki
      · exact hact_lt_not_pack i hik
      · rw [hact_k_rej hpl]; exact Action.noConfusion
      · rw [hact_gt i hki]; exact Action.noConfusion
    obtain ⟨S, hSle, hSeq⟩ := exists_optPacking ys
    let Rpick : Finset (Fin xs.length) := S.map emb
    have hRpick_sub : Rpick ⊆ (algTiny α).reservedIndices xs := by
      rw [hres_eq]
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hj_lt_l : j.val < l.length := by
        have h1 : j.val < l.length + 1 := hys_len ▸ j.isLt
        have h2 : j.val ≠ l.length := by
          intro heq
          apply hpl
          rw [triggerPackLast_iff]
          have hpos : 0 < ys.length := by omega
          refine ⟨S, ⟨hpos, ?_⟩, hSle, hSeq⟩
          have hjeq : (⟨ys.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ : Fin ys.length) = j := by
            apply Fin.ext; dsimp only; omega
          rwa [hjeq]
        omega
      have hmem_l : emb j ∈ l := by
        change L[j.val]'(by simp [L]; omega) ∈ l
        simp only [L, List.getElem_append_left hj_lt_l]
        exact List.getElem_mem hj_lt_l
      exact (hmem (emb j)).mp hmem_l
    have hsum_eq : packingSum xs Rpick = packingSum ys S := by
      rw [packingSum_eq_sum, packingSum_eq_sum]
      simp only [Rpick, Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => hemb_get j
    have hp_sum : (algTiny α).packedSum xs = 0 := by
      rw [OnlineAlgorithm.packedSum_eq, hp_eq, packingSum_empty]
    have hfit : (algTiny α).packedSum xs + packingSum xs Rpick ≤ 1 := by
      rw [hp_sum, zero_add, hsum_eq]; exact hSle
    have hle_pick := algTiny_le_finalPick hxs hRpick_sub hfit
    rw [OnlineAlgorithm.finalPackedSum_eq, ← hSeq, ← hsum_eq, hp_sum, zero_add]
    exact hle_pick

/-- If Algorithm 1 stops during the run on `xs`, its gain is at least `1 / tinyRatio α`. -/
private theorem algTiny_gain_ge_of_stopped {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs) (hstop : (tinyRun α xs).2 = true) :
    1 / tinyRatio α ≤ (algTiny α).gain α xs := by
  classical
  have hex : ∃ k : Fin xs.length, (tinyRun α (xs.take (k.val + 1))).2 = true := by
    have hne : xs ≠ [] := by
      rintro rfl
      simp [tinyRun_nil] at hstop
    have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
    refine ⟨⟨xs.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩, ?_⟩
    have : xs.length - 1 + 1 = xs.length := Nat.sub_add_cancel hpos
    rw [this, List.take_length]
    exact hstop
  let Sstop := Finset.univ.filter (fun k : Fin xs.length =>
    (tinyRun α (xs.take (k.val + 1))).2 = true)
  have hSne : Sstop.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k := Sstop.min' hSne
  have hk_stop : (tinyRun α (xs.take (k.val + 1))).2 = true :=
    (Finset.mem_filter.mp (Finset.min'_mem Sstop hSne)).2
  have hk_before : (tinyRun α (xs.take k.val)).2 = false := by
    cases hkval : k.val with
    | zero => rfl
    | succ m' =>
      have hm'lt : m' < xs.length := by omega
      let prev : Fin xs.length := ⟨m', hm'lt⟩
      have hlt : prev < k := by simp [prev, Fin.lt_def, hkval]
      have hnot : prev ∉ Sstop := fun hm => absurd (Finset.min'_le Sstop prev hm) (not_le.mpr hlt)
      have hf : (tinyRun α (xs.take (m' + 1))).2 ≠ true := by
        intro htr
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ prev, htr⟩)
      exact Bool.eq_false_iff.mpr hf
  have hstep_k_stop : (tinyStep α (tinyRun α (xs.take k.val)) xs[k]).2.2 = true := by
    rw [List.take_succ_eq_append_getElem k.isLt, tinyRun_append_singleton] at hk_stop
    exact hk_stop
  set res_k := (tinyRun α (xs.take k.val)).1
  set R_k := res_k.sum
  have hcond_k : ¬ (xs[k] + R_k * (1 - α) < 1 / tinyRatio α) ∧
      (xs[k] + R_k ≤ 1 ∨ (∀ y ∈ res_k, y ≤ 1 - tinyMu α) ∨
        1 / tinyRatio α ≤ optGain (res_k ++ [xs[k]]) - R_k * α) := by
    unfold tinyStep at hstep_k_stop
    simp only [hk_before, Bool.false_eq_true, ↓reduceIte] at hstep_k_stop
    split_ifs at hstep_k_stop with h1 h2
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  have hact_gt : ∀ i : Fin xs.length, k < i → (algTiny α).action xs i = .reject := by
    intro i hki
    have hsplit : xs.take i.val = xs.take (k.val + 1) ++ (xs.take i.val).drop (k.val + 1) :=
      (List.take_append_drop (k.val + 1) (xs.take i.val)).symm.trans (by
        rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hki)])
    have hrun_i : (tinyRun α (xs.take i.val)).2 = true := by
      rw [hsplit]; exact (tinyRun_stopped_mono α _ _ hk_stop).1
    rw [algTiny_action]
    exact (tinyStep_stopped_mono α (tinyRun α (xs.take i.val)) xs[i] hrun_i).1
  have hact_lt_not_pack : ∀ i : Fin xs.length, i < k → (algTiny α).action xs i ≠ .pack := by
    intro i hik hp
    rw [algTiny_action] at hp
    have hst := (tinyStep_pack_sets_stopped α (tinyRun α (xs.take i.val)) xs[i] hp).2
    have hmem : i ∈ Sstop := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [List.take_succ_eq_append_getElem i.isLt, tinyRun_append_singleton]
      exact hst
    exact absurd (Finset.min'_le Sstop i hmem) (not_le.mpr hik)
  have hres_eq : (algTiny α).reservedIndices xs = tinyResBefore α xs k.val := by
    ext i
    rw [OnlineAlgorithm.mem_reservedIndices]
    simp only [tinyResBefore, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hri
      refine ⟨?_, hri⟩
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hik : i = k := Fin.ext heq.symm
        subst hik
        rw [algTiny_action] at hri
        unfold tinyStep at hri
        have hnotlt : ¬ (xs[k] + (tinyRun α (xs.take k.val)).1.sum * (1 - α) < 1 / tinyRatio α) :=
          hcond_k.1
        simp only [hk_before, Bool.false_eq_true, ↓reduceIte, hnotlt] at hri
        split_ifs at hri
      · rw [hact_gt i hlt] at hri
        exact Action.noConfusion hri
    · exact fun h => h.2
  have hres_sum : (algTiny α).reservedSum xs = R_k := by
    rw [OnlineAlgorithm.reservedSum_eq, hres_eq,
      ← tinyRun_sum_eq_packingSum α xs k.val (le_of_lt k.isLt)]
  have hact_k : (algTiny α).action xs k =
      if triggerPackLast (res_k ++ [xs[k]]) then .pack else .reject := by
    rw [algTiny_action]
    unfold tinyStep
    have hnotlt : ¬ (xs[k] + (tinyRun α (xs.take k.val)).1.sum * (1 - α) < 1 / tinyRatio α) :=
      hcond_k.1
    have htrig : xs[k] + (tinyRun α (xs.take k.val)).1.sum ≤ 1 ∨
        (∀ y ∈ (tinyRun α (xs.take k.val)).1, y ≤ 1 - tinyMu α) ∨
        1 / tinyRatio α ≤ optGain ((tinyRun α (xs.take k.val)).1 ++ [xs[k]]) -
          (tinyRun α (xs.take k.val)).1.sum * α := hcond_k.2
    simp only [hk_before, Bool.false_eq_true, ↓reduceIte, hnotlt, htrig]
    split_ifs <;> rfl
  have hfinal_ge : optGain (res_k ++ [xs[k]]) ≤ (algTiny α).finalPackedSum xs :=
    algTiny_stopped_finalPackedSum_ge hxs hres_eq hact_lt_not_pack hact_gt
      (fun h => by rw [hact_k]; simpa [res_k, Fin.getElem_fin] using h)
      (fun h => by rw [hact_k]; simpa [res_k, Fin.getElem_fin] using h)
  have hgain_ge : optGain (res_k ++ [xs[k]]) - α * R_k ≤ (algTiny α).gain α xs := by
    rw [OnlineAlgorithm.gain_eq, hres_sum]
    linarith
  have hge_thresh : 1 / tinyRatio α ≤ xs[k] + R_k * (1 - α) := not_lt.mp hcond_k.1
  have hval_rk : ValidInstance (res_k ++ [xs[k]]) := by
    rw [validInstance_iff]
    intro y hy
    rcases List.mem_append.mp hy with hyr | hyk
    · obtain ⟨i, _, rfl⟩ := (tinyRun_mem_iff α xs k.val (le_of_lt k.isLt) y).mp hyr
      exact ⟨hxs.getElem_nonneg i, hxs.getElem_le_one i⟩
    · simp only [List.mem_singleton] at hyk
      subst hyk
      exact ⟨hxs.getElem_nonneg k, hxs.getElem_le_one k⟩
  rcases hcond_k.2 with hfit | hsmall | hpopt
  · have hsum_le : (res_k ++ [xs[k]]).sum ≤ 1 := by
      rw [List.sum_append, List.sum_singleton]; linarith
    have hopt_eq : optGain (res_k ++ [xs[k]]) = R_k + xs[k] := by
      rw [optGain_eq_sum_of_sum_le_one hval_rk hsum_le, List.sum_append, List.sum_singleton]
    linarith
  · by_cases hfit : xs[k] + R_k ≤ 1
    · have hsum_le : (res_k ++ [xs[k]]).sum ≤ 1 := by
        rw [List.sum_append, List.sum_singleton]; linarith
      have hopt_eq : optGain (res_k ++ [xs[k]]) = R_k + xs[k] := by
        rw [optGain_eq_sum_of_sum_le_one hval_rk hsum_le, List.sum_append, List.sum_singleton]
      linarith
    · push Not at hfit
      have hdisj : Disjoint ({k} : Finset (Fin xs.length)) (tinyResBefore α xs k.val) := by
        rw [Finset.disjoint_singleton_left]
        intro hkmem
        simp only [tinyResBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
        exact Nat.lt_irrefl k.val hkmem.1
      have hU_small : ∀ i ∈ tinyResBefore α xs k.val, xs[i] ≤ 1 - tinyMu α := by
        intro i hi
        exact hsmall xs[i] ((tinyRun_mem_iff α xs k.val (le_of_lt k.isLt) xs[i]).mpr ⟨i, hi, rfl⟩)
      have hover : 1 < packingSum xs {k} + packingSum xs (tinyResBefore α xs k.val) := by
        rw [packingSum_singleton, ← tinyRun_sum_eq_packingSum α xs k.val (le_of_lt k.isLt)]
        exact hfit
      obtain ⟨T, hTU, hTle, hTgt⟩ := exists_greedy_packing hdisj
        (by simpa using hxs.getElem_le_one k) hU_small hover
      have hsub : {k} ∪ T ⊆ insert k (tinyResBefore α xs k.val) := by
        intro i hi
        rcases Finset.mem_union.mp hi with hk1 | hT1
        · rw [Finset.mem_singleton.mp hk1]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hTU hT1)
      have hopt_gt : tinyMu α < optGain (res_k ++ [xs[k]]) :=
        lt_of_lt_of_le hTgt (packingSum_le_optGain_tinyRun α xs k hsub hTle)
      have hR_lt : R_k < tinyMu α := by
        have h1 := tinyRun_sum_mul_lt hα0 hxs k.val (le_of_lt k.isLt)
        have h1α : 0 < 1 - α := sub_pos.mpr hα1
        have hρ : 0 < tinyRatio α := tinyRatio_pos α
        unfold tinyMu
        rw [lt_div_iff₀ (mul_pos hρ h1α)]
        have h2 := (lt_div_iff₀ hρ).mp h1
        linarith
      have hmu_id : tinyMu α - α * tinyMu α = 1 / tinyRatio α := by
        unfold tinyMu
        have h1α : (1 - α) ≠ 0 := ne_of_gt (sub_pos.mpr hα1)
        have hρ : tinyRatio α ≠ 0 := ne_of_gt (tinyRatio_pos α)
        field_simp [h1α, hρ]
      nlinarith
  · linarith

/-- Algorithm 1 (`alg:alphatinyupperb`) achieves competitive ratio `tinyRatio α` for all
`0 < α < 1` (in particular for `0 < α ≤ √2 - 1`). -/
theorem algTiny_competitive {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsCompetitive α (algTiny α) (tinyRatio α) := by
  classical
  have hρ_pos : 0 < tinyRatio α := tinyRatio_pos α
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [isCompetitive_iff]
  refine ⟨hρ_pos, fun xs hxs => ?_⟩
  by_cases hstop : (tinyRun α xs).2 = true
  · have hgain := algTiny_gain_ge_of_stopped hα0.le hα1 hxs hstop
    have hopt := optGain_le_one xs
    have h1 : 1 ≤ tinyRatio α * (algTiny α).gain α xs := by
      have := (div_le_iff₀ hρ_pos).mp hgain
      linarith
    exact hopt.trans h1
  · have hrun_false : ∀ m (hm : m ≤ xs.length), (tinyRun α (xs.take m)).2 = false := by
      intro m hm
      by_contra hne
      have ht : (tinyRun α (xs.take m)).2 = true := Bool.eq_true_of_not_eq_false hne
      have hsplit : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
      have : (tinyRun α xs).2 = true := by
        rw [hsplit]; exact (tinyRun_stopped_mono α _ _ ht).1
      exact hstop this
    have hp_empty : (algTiny α).packedIndices xs = ∅ := by
      ext i
      rw [OnlineAlgorithm.mem_packedIndices]
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      rw [algTiny_action] at hp
      have hst := (tinyStep_pack_sets_stopped α (tinyRun α (xs.take i.val)) xs[i] hp).2
      have htr : (tinyRun α (xs.take (i.val + 1))).2 = true := by
        rw [List.take_succ_eq_append_getElem i.isLt, tinyRun_append_singleton]; exact hst
      exact Bool.noConfusion ((hrun_false (i.val + 1) i.isLt).symm.trans htr)
    have hres_all : tinyResBefore α xs xs.length = (algTiny α).reservedIndices xs := by
      ext i
      rw [OnlineAlgorithm.mem_reservedIndices]
      simp [tinyResBefore]
    have hR_lt_mu : (algTiny α).reservedSum xs < tinyMu α := by
      have h1 := tinyRun_sum_mul_lt hα0.le hxs xs.length le_rfl
      rw [tinyRun_sum_eq_packingSum α xs xs.length le_rfl, hres_all] at h1
      rw [OnlineAlgorithm.reservedSum_eq]
      unfold tinyMu
      rw [lt_div_iff₀ (mul_pos hρ_pos h1α)]
      have h2 := (lt_div_iff₀ hρ_pos).mp h1
      linarith
    have hR_lt_one : (algTiny α).reservedSum xs < 1 := lt_trans hR_lt_mu (tinyMu_lt_one hα1)
    have hgain_eq : (algTiny α).gain α xs = (1 - α) * (algTiny α).reservedSum xs := by
      have hp_sum : (algTiny α).packedSum xs = 0 := by
        rw [OnlineAlgorithm.packedSum_eq, hp_empty, packingSum_empty]
      have hle_pick := algTiny_le_finalPick hxs
        (S := (algTiny α).reservedIndices xs) (Finset.Subset.refl _)
        (by rw [hp_sum, zero_add, ← OnlineAlgorithm.reservedSum_eq]; exact hR_lt_one.le)
      have hpick_le : packingSum xs ((algTiny α).finalPick xs) ≤ (algTiny α).reservedSum xs := by
        rw [OnlineAlgorithm.reservedSum_eq]
        exact packingSum_le_of_subset hxs ((algTiny α).finalPick_subset_reservedIndices hxs)
      have hpick_eq : packingSum xs ((algTiny α).finalPick xs) = (algTiny α).reservedSum xs :=
        le_antisymm hpick_le (by rwa [← OnlineAlgorithm.reservedSum_eq] at hle_pick)
      rw [OnlineAlgorithm.gain_eq, OnlineAlgorithm.finalPackedSum_eq, hp_sum, zero_add, hpick_eq]
      ring
    have hrej_props : ∀ i : Fin xs.length, i ∉ (algTiny α).reservedIndices xs →
        ∃ j ∈ tinyResBefore α xs i.val,
          1 - tinyMu α < xs[j] ∧
          1 < xs[i] + xs[j] ∧
          1 / 2 < xs[i] ∧
          xs[i] + packingSum xs ((tinyResBefore α xs i.val).erase j) <
            1 / tinyRatio α + α * packingSum xs (tinyResBefore α xs i.val) := by
      intro i hi_not_res
      have hnot_res_act : (algTiny α).action xs i ≠ .reserve := by
        rwa [OnlineAlgorithm.mem_reservedIndices] at hi_not_res
      have hnot_stop_i : (tinyRun α (xs.take i.val)).2 = false := hrun_false i.val (le_of_lt i.isLt)
      have hnot_stop_i1 : (tinyRun α (xs.take (i.val + 1))).2 = false :=
        hrun_false (i.val + 1) i.isLt
      rw [List.take_succ_eq_append_getElem i.isLt, tinyRun_append_singleton] at hnot_stop_i1
      set res_i := (tinyRun α (xs.take i.val)).1
      set R_i := res_i.sum
      have hR_i_eq : R_i = packingSum xs (tinyResBefore α xs i.val) :=
        tinyRun_sum_eq_packingSum α xs i.val (le_of_lt i.isLt)
      have hfail : ¬ (xs[i] + R_i * (1 - α) < 1 / tinyRatio α) ∧
          ¬ (xs[i] + R_i ≤ 1 ∨ (∀ y ∈ res_i, y ≤ 1 - tinyMu α) ∨
            1 / tinyRatio α ≤ optGain (res_i ++ [xs[i]]) - R_i * α) := by
        have hstep_f : (tinyStep α (tinyRun α (xs.take i.val)) xs[i]).2.2 = false := hnot_stop_i1
        have hact_nr : (tinyStep α (tinyRun α (xs.take i.val)) xs[i]).1 ≠ .reserve := by
          simpa [algTiny_action] using hnot_res_act
        unfold tinyStep at hstep_f hact_nr
        simp only [hnot_stop_i, Bool.false_eq_true, ↓reduceIte] at hstep_f hact_nr
        split_ifs at hstep_f hact_nr with h1 h2
        · exact absurd rfl hact_nr
        · exact ⟨h1, h2⟩
      push Not at hfail
      obtain ⟨_, hover_i, ⟨y, hy_mem, hy_big⟩, hpopt_lt⟩ := hfail
      obtain ⟨j, hj_in, rfl⟩ := (tinyRun_mem_iff α xs i.val (le_of_lt i.isLt) y).mp hy_mem
      have hj_res : (algTiny α).action xs j = .reserve := (Finset.mem_filter.mp hj_in).2.2
      have hR_i_lt_mu : R_i < tinyMu α := by
        have h1 := tinyRun_sum_mul_lt hα0.le hxs i.val (le_of_lt i.isLt)
        unfold tinyMu
        rw [lt_div_iff₀ (mul_pos hρ_pos h1α)]
        have h2 := (lt_div_iff₀ hρ_pos).mp h1
        linarith
      have hpopt_lt_mu : optGain (res_i ++ [xs[i]]) < tinyMu α := by
        have hmu_id : 1 / tinyRatio α + tinyMu α * α = tinyMu α := by
          unfold tinyMu
          have h1α_ne : (1 - α) ≠ 0 := ne_of_gt h1α
          have hρ_ne : tinyRatio α ≠ 0 := ne_of_gt hρ_pos
          field_simp [h1α_ne, hρ_ne]
          ring
        nlinarith
      let U := (tinyResBefore α xs i.val).erase j
      have hU_small : ∀ r ∈ U, xs[r] ≤ 1 - tinyMu α := by
        intro r hr
        have hr_ne : r ≠ j := (Finset.mem_erase.mp hr).1
        have hr_in : r ∈ tinyResBefore α xs i.val := (Finset.mem_erase.mp hr).2
        have hr_res : (algTiny α).action xs r = .reserve := (Finset.mem_filter.mp hr_in).2.2
        by_contra hgt
        push Not at hgt
        exact hr_ne (tinyRun_at_most_one_large hα1 hxs hr_res hj_res hgt.le hy_big.le)
      have hi_not_res_i : i ∉ tinyResBefore α xs i.val := by simp [tinyResBefore]
      have hi_not_U : i ∉ U := fun h => hi_not_res_i (Finset.mem_of_mem_erase h)
      have hj_not_U : j ∉ U := Finset.notMem_erase j _
      have hi_ne_j : i ≠ j := fun heq => hi_not_res_i (heq ▸ hj_in)
      have hiU_fit : xs[i] + packingSum xs U ≤ 1 := by
        by_contra hover_U
        push Not at hover_U
        have hdisj : Disjoint ({i} : Finset (Fin xs.length)) U :=
          Finset.disjoint_singleton_left.mpr hi_not_U
        obtain ⟨T, hTU, hTle, hTgt⟩ := exists_greedy_packing hdisj
          (by simpa using hxs.getElem_le_one i) hU_small (by simpa using hover_U)
        have hsub : {i} ∪ T ⊆ insert i (tinyResBefore α xs i.val) := by
          intro r hr
          rcases Finset.mem_union.mp hr with hr1 | hr2
          · rw [Finset.mem_singleton.mp hr1]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (hTU hr2))
        have hle := packingSum_le_optGain_tinyRun α xs i hsub hTle
        linarith
      have hiU_lt : xs[i] + packingSum xs U <
          1 / tinyRatio α + α * packingSum xs (tinyResBefore α xs i.val) := by
        have hdisj : Disjoint ({i} : Finset (Fin xs.length)) U :=
          Finset.disjoint_singleton_left.mpr hi_not_U
        have hsum_eq : packingSum xs ({i} ∪ U) = xs[i] + packingSum xs U := by
          rw [packingSum_union_disjoint xs hdisj, packingSum_singleton]
        have hsub : {i} ∪ U ⊆ insert i (tinyResBefore α xs i.val) := by
          intro r hr
          rcases Finset.mem_union.mp hr with hr1 | hr2
          · rw [Finset.mem_singleton.mp hr1]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hr2)
        have hle := packingSum_le_optGain_tinyRun α xs i hsub (hsum_eq.le.trans hiU_fit)
        rw [hsum_eq] at hle
        rw [← hR_i_eq]
        linarith
      have hij_gt : 1 < xs[i] + xs[j] := by
        by_contra hfit_ij
        push Not at hfit_ij
        have hdisj : Disjoint ({i, j} : Finset (Fin xs.length)) U := by
          rw [Finset.disjoint_left]
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr2
          · exact hi_not_U
          · rw [Finset.mem_singleton.mp hr2]; exact hj_not_U
        have hsum_ij : packingSum xs ({i, j} : Finset (Fin xs.length)) = xs[i] + xs[j] :=
          packingSum_pair xs hi_ne_j
        have hR_split : xs[j] + packingSum xs U = R_i := by
          rw [hR_i_eq]
          exact add_packingSum_erase xs hj_in
        obtain ⟨T, hTU, hTle, hTgt⟩ := exists_greedy_packing hdisj
          (hsum_ij.le.trans hfit_ij) hU_small (by rw [hsum_ij]; linarith)
        have hsub : {i, j} ∪ T ⊆ insert i (tinyResBefore α xs i.val) := by
          intro r hr
          rcases Finset.mem_union.mp hr with hr1 | hr2
          · rcases Finset.mem_insert.mp hr1 with rfl | hr1'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hr1']; exact Finset.mem_insert_of_mem hj_in
          · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (hTU hr2))
        have hle := packingSum_le_optGain_tinyRun α xs i hsub hTle
        linarith
      have hxj_lt : xs[j] < 1 / tinyRatio α := by
        have hact : (tinyStep α (tinyRun α (xs.take j.val)) xs[j]).1 = .reserve := by
          simpa [algTiny_action] using hj_res
        have hlt : xs[j] + (tinyRun α (xs.take j.val)).1.sum * (1 - α) < 1 / tinyRatio α := by
          unfold tinyStep at hact
          split_ifs at hact with hs hlt; simp_all
        have hsum_nn : 0 ≤ (tinyRun α (xs.take j.val)).1.sum := by
          rw [tinyRun_sum_eq_packingSum α xs j.val (le_of_lt j.isLt)]
          exact packingSum_nonneg hxs _
        nlinarith
      have hxi_half : 1 / 2 < xs[i] := by
        have hinv : 1 / tinyRatio α ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (two_le_tinyRatio α)
        linarith
      exact ⟨j, hj_in, hy_big, hij_gt, hxi_half, hiU_lt⟩
    obtain ⟨O, hOle, hOeq⟩ := exists_optPacking xs
    rw [← hOeq, hgain_eq]
    by_cases hall : O ⊆ (algTiny α).reservedIndices xs
    · have hO_le_R : packingSum xs O ≤ (algTiny α).reservedSum xs := by
        rw [OnlineAlgorithm.reservedSum_eq]
        exact packingSum_le_of_subset hxs hall
      have h1_lt : 1 < tinyRatio α * (1 - α) := one_lt_tinyRatio_mul_one_sub hα1
      have hR_nn : 0 ≤ (algTiny α).reservedSum xs := by
        rw [OnlineAlgorithm.reservedSum_eq]; exact packingSum_nonneg hxs _
      nlinarith
    · rw [Finset.not_subset] at hall
      obtain ⟨i, hiO, hi_not_res⟩ := hall
      obtain ⟨j, hj_in, _, hij_gt, hxi_half, hiU_lt⟩ := hrej_props i hi_not_res
      have hO_sub : O.erase i ⊆ (algTiny α).reservedIndices xs := by
        intro r hr
        by_contra hr_not_res
        obtain ⟨_, _, _, _, hxr_half, _⟩ := hrej_props r hr_not_res
        have hr_ne : r ≠ i := (Finset.mem_erase.mp hr).1
        have hrO : r ∈ O := (Finset.mem_erase.mp hr).2
        have hpair : ({r, i} : Finset (Fin xs.length)) ⊆ O := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact hrO
          · rw [Finset.mem_singleton.mp hz1]; exact hiO
        have hpair_le : xs[r] + xs[i] ≤ packingSum xs O := by
          rw [← packingSum_pair xs hr_ne]
          exact packingSum_le_of_subset hxs hpair
        linarith
      have hj_not_O : j ∉ O := by
        intro hjO
        have hi_ne_j : i ≠ j := by
          intro heq
          have hj_lt : j.val < i.val := (Finset.mem_filter.mp hj_in).2.1
          omega
        have hpair : ({i, j} : Finset (Fin xs.length)) ⊆ O := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact hiO
          · rw [Finset.mem_singleton.mp hz1]; exact hjO
        have hpair_le : xs[i] + xs[j] ≤ packingSum xs O := by
          rw [← packingSum_pair xs hi_ne_j]
          exact packingSum_le_of_subset hxs hpair
        linarith
      have hO_sub_erase : O.erase i ⊆ ((algTiny α).reservedIndices xs).erase j := by
        intro r hr
        rw [Finset.mem_erase]
        refine ⟨fun heq => hj_not_O (heq ▸ (Finset.mem_erase.mp hr).2), hO_sub hr⟩
      let res_all := (algTiny α).reservedIndices xs
      let res_i := tinyResBefore α xs i.val
      have hres_i_sub : res_i ⊆ res_all := by
        intro r hr
        rw [OnlineAlgorithm.mem_reservedIndices]
        exact (Finset.mem_filter.mp hr).2.2
      have hj_res_all : j ∈ res_all := hres_i_sub hj_in
      let b := packingSum xs (res_i.erase j)
      let a := packingSum xs (res_all \ res_i)
      have hb_nn : 0 ≤ b := packingSum_nonneg hxs _
      have ha_nn : 0 ≤ a := packingSum_nonneg hxs _
      have hres_i_split : packingSum xs res_i = xs[j] + b :=
        (add_packingSum_erase xs hj_in).symm
      have hres_all_split : (algTiny α).reservedSum xs = xs[j] + b + a := by
        have hdisj : Disjoint res_i (res_all \ res_i) := Finset.disjoint_sdiff
        have hunion : res_i ∪ (res_all \ res_i) = res_all := Finset.union_sdiff_of_subset hres_i_sub
        rw [OnlineAlgorithm.reservedSum_eq]
        change packingSum xs res_all = xs[j] + b + a
        rw [← hunion, packingSum_union_disjoint xs hdisj, hres_i_split]
      have herase_split : packingSum xs (res_all.erase j) = b + a := by
        have h1 : xs[j] + packingSum xs (res_all.erase j) = (algTiny α).reservedSum xs := by
          rw [OnlineAlgorithm.reservedSum_eq]
          exact add_packingSum_erase xs hj_res_all
        linarith
      have hO_bound : packingSum xs O ≤ xs[i] + b + a := by
        have h1 : xs[i] + packingSum xs (O.erase i) = packingSum xs O :=
          add_packingSum_erase xs hiO
        have h2 : packingSum xs (O.erase i) ≤ packingSum xs (res_all.erase j) :=
          packingSum_le_of_subset hxs hO_sub_erase
        linarith
      have hxi_b : xs[i] + b < 1 / tinyRatio α + α * (xs[j] + b) := by
        rwa [← hres_i_split]
      have hxj_lb : 1 - 1 / tinyRatio α < (1 + α) * xs[j] := by nlinarith
      have hquad : 1 ≤ (1 - α) * tinyRatio α ^ 2 - tinyRatio α := one_le_tinyRatio_quad hα1
      have hcoeff_pos : 0 < tinyRatio α * (1 - α) - α := by
        have := one_lt_tinyRatio_mul_one_sub hα1
        linarith
      have hkey_num : 1 + α ≤ (tinyRatio α * (1 - α) - α) * (tinyRatio α - 1) := by
        nlinarith
      have hkey_div : (1 + α) / tinyRatio α ≤
          (tinyRatio α * (1 - α) - α) * (1 - 1 / tinyRatio α) := by
        have h1 : (tinyRatio α * (1 - α) - α) * (1 - 1 / tinyRatio α) =
            (tinyRatio α * (1 - α) - α) * (tinyRatio α - 1) / tinyRatio α := by
          field_simp [ne_of_gt hρ_pos]
        rw [h1]
        exact div_le_div_of_nonneg_right hkey_num hρ_pos.le
      have hxj_final : 1 / tinyRatio α + α * xs[j] ≤ tinyRatio α * (1 - α) * xs[j] := by
        have h1 : (1 + α) / tinyRatio α < (tinyRatio α * (1 - α) - α) * ((1 + α) * xs[j]) :=
          lt_of_le_of_lt hkey_div (mul_lt_mul_of_pos_left hxj_lb hcoeff_pos)
        have h1α_pos : 0 < 1 + α := by linarith
        have h2 : (1 + α) * (1 / tinyRatio α) <
            (1 + α) * ((tinyRatio α * (1 - α) - α) * xs[j]) := by
          have : (1 + α) * (1 / tinyRatio α) = (1 + α) / tinyRatio α := by ring
          linarith
        have h3 := lt_of_mul_lt_mul_left h2 h1α_pos.le
        linarith
      have h1_lt : 1 < tinyRatio α * (1 - α) := one_lt_tinyRatio_mul_one_sub hα1
      rw [hres_all_split]
      nlinarith

/-- Theorem 1 (`thm:ubtiny`, `main.tex:515-518`): For `0 < α < √2 - 1`, there exists an online
algorithm for `ReserveKP` achieving competitive ratio
`max { (1 + √(5 - 4α)) / (2(1 - α)), 2 }`. -/
theorem thm_ubtiny {α : ℝ} (hα0 : 0 < α) (hα : α < Real.sqrt 2 - 1) :
    ∃ A : OnlineAlgorithm,
      IsCompetitive α A (max ((1 + Real.sqrt (5 - 4 * α)) / (2 * (1 - α))) 2) := by
  have hα1 : α < 1 := by
    have hsq2 : Real.sqrt 2 < 2 := by
      have : (2 : ℝ) < 2 ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr this
    linarith
  exact ⟨algTiny α, algTiny_competitive hα0 hα1⟩

end Papers.arxiv_2009_14043
