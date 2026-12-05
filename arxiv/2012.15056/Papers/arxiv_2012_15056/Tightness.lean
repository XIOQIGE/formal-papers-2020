module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15056.TightnessConstruction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Online Competitive Ratio Analysis (Section 3.3)

This module formalizes Section 3.3 (*Tightness of Analysis*, `main.tex:298-313`) of Debarsho
Sannyasi, *"Improved Approximation Algorithms for Weighted Edge Coloring of Graphs"*
(`arXiv:2012.15056`):

- **Algorithm 1 (NEXT-FIT) tightness** (`theorem_tightness_nextFit`,
  `corollary_tightness_nextFit_ratio`): explicit family with `m(k) = k² + k`, `t(k) = k`
  (`t / m → 0`), where Algorithm 1 assigns color `4k² - 2k - 1` (`≥ 4k² - 2k` colors), matching the
  asymptotic upper bound `4` exactly.
- **Algorithm 2 (HARMONIC₁₂) tightness** (`theorem_tightness_harmonic12`,
  `corollary_tightness_harmonic12_ratio`): explicit family with `m(k) = 42k²`, `t(k) = k`
  (`t / m → 0`), where Algorithm 2 assigns color `142k² - 71k - 1` (`≥ 142k² - 71k` colors), giving
  asymptotic competitive ratio `71 / 21 ≈ 3.38095 > 3.38`.
- **Upper-bound clarification for `3.386m`** (`theorem_harmonic12_ratio_lt_3386`): because
  Algorithm 2 uses at most `(782 / 231) m + 24 t` colors (`782 / 231 ≈ 3.38528 < 3.386`), no family
  with `t = o(m)` can attain `3.386 m` colors under HARMONIC₁₂.
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

universe u v

/-! ### Algorithm 1 (NEXT-FIT) tightness: exact asymptotic ratio `4` -/

/-- Alternating NEXT-FIT gadget weight profile on `Fin n` for scale parameter `k`. -/
noncomputable def tightNFWeight (k : ℕ) {n : ℕ} (j : Fin n) : ℝ :=
  if j.1 % 2 = 0 then (1 : ℝ) / (2 * (k : ℝ) ^ 2) else 1 - (1 : ℝ) / (4 * (k : ℝ) ^ 2)

private theorem tightNFWeight_unit {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (j : Fin n) :
    IsUnitWeight (tightNFWeight k j) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  simp only [tightNFWeight]
  split_ifs
  · refine IsUnitWeight.of_bounds (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · refine IsUnitWeight.of_bounds ?_ ?_
    · have hle : (1 : ℝ) / (4 * (k : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have hpos : (0 : ℝ) < (1 : ℝ) / (4 * (k : ℝ) ^ 2) := by positivity
      linarith

private theorem tightNFWeight_canPack {k q : ℕ} (hk : 1 ≤ k) (hq : q ≤ k ^ 2) :
    CanPackInBins (Finset.univ : Finset (Fin (2 * q))) (tightNFWeight k) (q + 1) := by
  classical
  rw [canPackInBins_iff]
  refine ⟨fun j ↦ if j.1 % 2 = 0 then 0 else 1 + j.1 / 2, ?_, ?_⟩
  · intro j _
    dsimp only
    split_ifs
    · omega
    · have := j.2; omega
  · intro b hb
    set S := (Finset.univ : Finset (Fin (2 * q))).filter
      fun j ↦ (if j.1 % 2 = 0 then 0 else 1 + j.1 / 2) = b
    by_cases hb0 : b = 0
    · subst hb0
      have hsub : S ⊆ Finset.univ.image (fun r : Fin q ↦ (⟨2 * r.1, by omega⟩ : Fin (2 * q))) := by
        intro j hj
        have hfb : (if j.1 % 2 = 0 then 0 else 1 + j.1 / 2) = 0 := (Finset.mem_filter.1 hj).2
        have heven : j.1 % 2 = 0 := by
          by_contra hodd
          simp only [hodd, ↓reduceIte] at hfb
          omega
        refine Finset.mem_image.2
          ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      have hcard : S.card ≤ k ^ 2 :=
        (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp; omega))
      have hval : ∀ j ∈ S, tightNFWeight k j = (1 : ℝ) / (2 * (k : ℝ) ^ 2) := fun j hj ↦ by
        have hfb : (if j.1 % 2 = 0 then 0 else 1 + j.1 / 2) = 0 := (Finset.mem_filter.1 hj).2
        have heven : j.1 % 2 = 0 := by
          by_contra hodd
          simp only [hodd, ↓reduceIte] at hfb
          omega
        simp [tightNFWeight, heven]
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      calc
        ∑ j ∈ S, tightNFWeight k j
          = ∑ _j ∈ S, (1 : ℝ) / (2 * (k : ℝ) ^ 2) := Finset.sum_congr rfl hval
        _ = (S.card : ℝ) * ((1 : ℝ) / (2 * (k : ℝ) ^ 2)) := by simp
        _ ≤ ((k ^ 2 : ℕ) : ℝ) * ((1 : ℝ) / (2 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)
        _ = (1 : ℝ) / 2 := by push_cast; field_simp
        _ ≤ 1 := by norm_num
    · have hcard1 : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        have hf₁ := (Finset.mem_filter.1 hj₁).2
        have hf₂ := (Finset.mem_filter.1 hj₂).2
        have ho₁ : j₁.1 % 2 ≠ 0 := by intro h; simp [h] at hf₁; exact hb0 hf₁.symm
        have ho₂ : j₂.1 % 2 ≠ 0 := by intro h; simp [h] at hf₂; exact hb0 hf₂.symm
        simp only [ho₁, ho₂, ↓reduceIte] at hf₁ hf₂
        exact Fin.ext (by omega)
      rcases S.eq_empty_or_nonempty with hemp | ⟨j₀, hj₀⟩
      · change ∑ j ∈ S, tightNFWeight k j ≤ 1
        rw [hemp]; simp
      · have hseq : S = {j₀} := Finset.eq_singleton_iff_unique_mem.2
          ⟨hj₀, fun j hj ↦ Finset.card_le_one.1 hcard1 j hj j₀ hj₀⟩
        change ∑ j ∈ S, tightNFWeight k j ≤ 1
        rw [hseq, Finset.sum_singleton]
        exact (tightNFWeight_unit hk j₀).le_one

private theorem tightNF_binBound {k : ℕ} (hk : 2 ≤ k) :
    let nPair := 2 * (k * (k - 1))
    let nHub := 2 * k
    HasVertexBinBound (tightGraph k nPair nHub)
      (tightWeight (tightNFWeight k) (tightNFWeight k)) (k ^ 2 + k) := by
  have hk1 : 1 ≤ k := by omega
  have hqp : k * (k - 1) ≤ k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
  have hqh : k ≤ k ^ 2 := by rw [pow_two]; exact Nat.le_mul_self k
  have hksub : k * (k - 1) + k = k ^ 2 := by
    have : k * (k - 1) + k = k * ((k - 1) + 1) := by ring
    rw [this, Nat.sub_add_cancel hk1, pow_two]
  exact tightGraph_hasVertexBinBound (tightNFWeight_canPack hk1 hqp) (tightNFWeight_canPack hk1 hqh)
    (by omega) (by nlinarith)

/-- **Section 3.3 tightness for Algorithm 1 (NEXT-FIT)**: for every `k ≥ 2`, there is a finite
loopless multigraph with `m = k² + k`, max simple degree `t = k`, unit edge weights, and a
complete duplicate-free arrival stream on which Algorithm 1 assigns color `4k² - 2k - 1` (requiring
at least `4k² - 2k` distinct colors). -/
theorem theorem_tightness_nextFit {k : ℕ} (hk : 2 ≤ k) :
    let G := tightGraph k (2 * (k * (k - 1))) (2 * k)
    let w := tightWeight (k := k) (nPair := 2 * (k * (k - 1))) (nHub := 2 * k)
      (tightNFWeight k) (tightNFWeight k)
    let arr := tightArrival k (2 * (k * (k - 1))) (2 * k)
    G.IsLoopless ∧
      IsUnitEdgeWeight w ∧
      HasVertexBinBound G w (k ^ 2 + k) ∧
      HasMaxSimpleDegree G k ∧
      arr.Nodup ∧
      (∀ e, e ∈ arr) ∧
      ∃ e, onlineNextFitColoring G w arr e = 4 * k ^ 2 - 2 * k - 1 := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hunit : IsUnitEdgeWeight
      (tightWeight (k := k) (nPair := 2 * (k * (k - 1))) (nHub := 2 * k)
        (tightNFWeight k) (tightNFWeight k)) :=
    tightWeight_isUnitEdgeWeight (tightNFWeight_unit hk1) (tightNFWeight_unit hk1)
  refine ⟨tightGraph_isLoopless _ _ _, hunit, tightNF_binBound hk,
    tightGraph_hasMaxSimpleDegree hk _ _, tightArrival_nodup _ _ _, tightArrival_full _ _ _, ?_⟩
  have hgt : 1 < (1 : ℝ) / (2 * (k : ℝ) ^ 2) + (1 - (1 : ℝ) / (4 * (k : ℝ) ^ 2)) := by
    have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) < (1 : ℝ) / (4 * (k : ℝ) ^ 2) := by positivity
    have hdiff : (1 : ℝ) / (2 * (k : ℝ) ^ 2) - (1 : ℝ) / (4 * (k : ℝ) ^ 2) =
        (1 : ℝ) / (4 * (k : ℝ) ^ 2) := by ring
    linarith
  have hcnt : ∀ n : ℕ, classBinSum (tightNFWeight k) (fun _ ↦ ()) (List.finRange (2 * n)) =
      2 * n := by
    intro n
    rw [classBinSum_unit_eq]
    have hmap : (List.finRange (2 * n)).map (tightNFWeight k) =
        nfAlt ((1 : ℝ) / (2 * (k : ℝ) ^ 2)) (1 - (1 : ℝ) / (4 * (k : ℝ) ^ 2)) n := by
      rw [← range_two_mul_map_alt]
      exact finRange_map_eq_range (2 * n)
        (fun j ↦ if j % 2 = 0 then (1 : ℝ) / (2 * (k : ℝ) ^ 2)
          else 1 - (1 : ℝ) / (4 * (k : ℝ) ^ 2))
    rw [hmap]
    exact (nfAlt_spec hgt n).1
  have hBp := hcnt (k * (k - 1))
  have hBh := hcnt k
  rcases tightGraph_maxColor_achieved (k := k) (nPair := 2 * (k * (k - 1))) (nHub := 2 * k)
    hk1 (tightNFWeight k) (tightNFWeight k) (fun _ ↦ ()) (by rw [hBh]; omega) with ⟨e, he⟩
  refine ⟨e, ?_⟩
  change onlineColoring _ _ _ _ e = _
  rw [he, hBp, hBh]
  have hmul : 2 * (k * (k - 1)) + k * (2 * k) = 4 * k ^ 2 - 2 * k := by
    zify [hk1]
    have h4 : 2 * (k : ℤ) ≤ 4 * (k : ℤ) ^ 2 := by nlinarith
    have hnat : 2 * k ≤ 4 * k ^ 2 := by exact_mod_cast h4
    zify [hnat]
    ring
  rw [hmul]

/-- Asymptotic tightness limit for Algorithm 1: `t(k) / m(k) → 0` while the realized color-count
ratio `(4k² - 2k) / (k² + k) → 4`, matching Theorem 1's upper bound `4` exactly. -/
theorem corollary_tightness_nextFit_ratio :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k ^ 2 + k : ℕ) : ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((4 * k ^ 2 - 2 * k : ℕ) : ℝ) / ((k ^ 2 + k : ℕ) : ℝ))
        Filter.atTop (nhds 4) := by
  have hinv := tendsto_one_div_nat_zero
  have ht : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k ^ 2 + k : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ by positivity) ?_ hinv
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) hkpos]
    nlinarith
  refine ⟨ht, ?_⟩
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ 4 - 6 * ((k : ℝ) / ((k ^ 2 + k : ℕ) : ℝ)))
      Filter.atTop (nhds (4 - 6 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hle : 2 * k ≤ 4 * k ^ 2 := by nlinarith
  rw [Nat.cast_sub hle]
  push_cast
  have hpos : (k : ℝ) ^ 2 + (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ### Algorithm 2 (HARMONIC₁₂) tightness: asymptotic ratio `71 / 21 ≈ 3.38095 > 3.38` -/

private noncomputable def hmX1 : ℝ := (5001 : ℝ) / 10000
private noncomputable def hmX2 : ℝ := (10003 : ℝ) / 30000
private noncomputable def hmX3 : ℝ := (10007 : ℝ) / 70000
private noncomputable def hmX4 : ℝ := (10043 : ℝ) / 430000

/-- Four-class HARMONIC₁₂ gadget weight profile on `Fin (4 * N)`. -/
noncomputable def tightHMWeight (N : ℕ) (j : Fin (4 * N)) : ℝ :=
  if j.1 < N then hmX1
  else if j.1 < 2 * N then hmX2
  else if j.1 < 3 * N then hmX3
  else hmX4

private theorem hmX1_class : harmonicClass hmX1 = 0 :=
  harmonicClass_eq_of_bounds (k := 0) (by decide) (by norm_num [hmX1]) (by norm_num [hmX1])

private theorem hmX2_class : harmonicClass hmX2 = 1 :=
  harmonicClass_eq_of_bounds (k := 1) (by decide) (by norm_num [hmX2]) (by norm_num [hmX2])

private theorem hmX3_class : harmonicClass hmX3 = 5 :=
  harmonicClass_eq_of_bounds (k := 5) (by decide) (by norm_num [hmX3]) (by norm_num [hmX3])

private theorem hmX4_class : harmonicClass hmX4 = 11 :=
  harmonicClass_eq_eleven_iff.2 (by norm_num [hmX4])

private theorem hmX_sum_le_one : hmX1 + hmX2 + hmX3 + hmX4 ≤ 1 := by
  norm_num [hmX1, hmX2, hmX3, hmX4]

private theorem tightHMWeight_unit (N : ℕ) (j : Fin (4 * N)) :
    IsUnitWeight (tightHMWeight N j) := by
  simp only [tightHMWeight]
  split_ifs <;> exact IsUnitWeight.of_bounds (by norm_num [hmX1, hmX2, hmX3, hmX4])
    (by norm_num [hmX1, hmX2, hmX3, hmX4])

private theorem range_four_mul_split (N : ℕ) :
    List.range (4 * N) =
      List.range N ++ (List.range N).map (N + ·) ++
      (List.range N).map (2 * N + ·) ++ (List.range N).map (3 * N + ·) := by
  have h1 : 4 * N = 3 * N + N := by omega
  have h2 : 3 * N = 2 * N + N := by omega
  have h3 : 2 * N = N + N := by omega
  rw [h1, List.range_add, h2, List.range_add, h3, List.range_add]

private theorem filter_const_map_replicate {α β : Type*} (l : List α) (p : α → Bool) (f : α → β)
    (b : β) (hp : ∀ x ∈ l, p x = true) (hf : ∀ x ∈ l, f x = b) :
    (l.filter p).map f = List.replicate l.length b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [List.replicate_succ, hp x List.mem_cons_self, hf x List.mem_cons_self,
      ih (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy))
        (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))]

private theorem filter_false_nil {α : Type*} (l : List α) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [hp x List.mem_cons_self, ih (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy))]

private theorem hm_block_filter_eq (N : ℕ) (c : Fin 12) :
    ((List.finRange (4 * N)).filter fun j ↦ decide (harmonicClass (tightHMWeight N j) = c)).map
        (tightHMWeight N) =
      if c = 0 then List.replicate N hmX1
      else if c = 1 then List.replicate N hmX2
      else if c = 5 then List.replicate N hmX3
      else if c = 11 then List.replicate N hmX4
      else [] := by
  let f : ℕ → ℝ := fun j ↦
    if j < N then hmX1 else if j < 2 * N then hmX2 else if j < 3 * N then hmX3 else hmX4
  have htrans :
      ((List.finRange (4 * N)).filter fun j ↦ decide (harmonicClass (tightHMWeight N j) = c)).map
        (tightHMWeight N) =
      ((List.range (4 * N)).filter fun j ↦ decide (harmonicClass (f j) = c)).map f :=
    finRange_filter_map_eq_range (4 * N) (fun j ↦ decide (harmonicClass (f j) = c)) f
  rw [htrans, range_four_mul_split N]
  simp only [List.filter_append, List.map_append]
  have hseg1 : ∀ j ∈ List.range N, f j = hmX1 := fun j hj ↦ by
    have hlt : j < N := List.mem_range.1 hj
    simp [f, hlt]
  have hseg2 : ∀ j ∈ (List.range N).map (N + ·), f j = hmX2 := fun j hj ↦ by
    rcases List.mem_map.1 hj with ⟨r, hr, rfl⟩
    have hr' : r < N := List.mem_range.1 hr
    have h1 : ¬ (N + r < N) := by omega
    have h2 : N + r < 2 * N := by omega
    simp [f, h1, h2]
  have hseg3 : ∀ j ∈ (List.range N).map (2 * N + ·), f j = hmX3 := fun j hj ↦ by
    rcases List.mem_map.1 hj with ⟨r, hr, rfl⟩
    have hr' : r < N := List.mem_range.1 hr
    have h1 : ¬ (2 * N + r < N) := by omega
    have h2 : ¬ (2 * N + r < 2 * N) := by omega
    have h3 : 2 * N + r < 3 * N := by omega
    simp [f, h1, h2, h3]
  have hseg4 : ∀ j ∈ (List.range N).map (3 * N + ·), f j = hmX4 := fun j hj ↦ by
    rcases List.mem_map.1 hj with ⟨r, hr, rfl⟩
    have hr' : r < N := List.mem_range.1 hr
    have h1 : ¬ (3 * N + r < N) := by omega
    have h2 : ¬ (3 * N + r < 2 * N) := by omega
    have h3 : ¬ (3 * N + r < 3 * N) := by omega
    simp [f, h1, h2, h3]
  have hseg : ∀ (l : List ℕ) (x : ℝ) (c₀ : Fin 12),
      (∀ j ∈ l, f j = x) → harmonicClass x = c₀ →
      ((l.filter fun j ↦ decide (harmonicClass (f j) = c)).map f) =
        if c = c₀ then List.replicate l.length x else [] := by
    intro l x c₀ hfx hcl
    by_cases hc : c = c₀
    · subst hc
      simp only [↓reduceIte]
      exact filter_const_map_replicate l _ f x (fun j hj ↦ by simp [hfx j hj, hcl]) hfx
    · simp only [hc, ↓reduceIte]
      rw [filter_false_nil l _ (fun j hj ↦ by simp [hfx j hj, hcl, Ne.symm hc])]
      rfl
  rw [hseg _ hmX1 0 hseg1 hmX1_class, hseg _ hmX2 1 hseg2 hmX2_class,
    hseg _ hmX3 5 hseg3 hmX3_class, hseg _ hmX4 11 hseg4 hmX4_class]
  simp only [List.length_range, List.length_map]
  fin_cases c <;> simp

private theorem hm_block_count_eq (q : ℕ) :
    classBinSum (tightHMWeight (42 * q)) harmonicClass (List.finRange (4 * (42 * q))) = 71 * q := by
  classical
  have h1 : nextFitCount (List.replicate (42 * q) hmX1) = 42 * q := by
    simpa [one_mul] using (nextFitCount_replicate_mul (d := 1) (x := hmX1) (by decide)
      (by norm_num [hmX1]) (by norm_num [hmX1]) (by norm_num [hmX1]) (42 * q)).1
  have h2 : nextFitCount (List.replicate (42 * q) hmX2) = 21 * q := by
    have hmul : 42 * q = 2 * (21 * q) := by omega
    rw [hmul]
    exact (nextFitCount_replicate_mul (d := 2) (x := hmX2) (by decide)
      (by norm_num [hmX2]) (by norm_num [hmX2]) (by norm_num [hmX2]) (21 * q)).1
  have h3 : nextFitCount (List.replicate (42 * q) hmX3) = 7 * q := by
    have hmul : 42 * q = 6 * (7 * q) := by omega
    rw [hmul]
    exact (nextFitCount_replicate_mul (d := 6) (x := hmX3) (by decide)
      (by norm_num [hmX3]) (by norm_num [hmX3]) (by norm_num [hmX3]) (7 * q)).1
  have h4 : nextFitCount (List.replicate (42 * q) hmX4) = q :=
    (nextFitCount_replicate_mul (d := 42) (x := hmX4) (by decide)
      (by norm_num [hmX4]) (by norm_num [hmX4]) (by norm_num [hmX4]) q).1
  have hsum : classBinSum (tightHMWeight (42 * q)) harmonicClass (List.finRange (4 * (42 * q))) =
      ∑ c : Fin 12, nextFitCount
        (if c = 0 then List.replicate (42 * q) hmX1
        else if c = 1 then List.replicate (42 * q) hmX2
        else if c = 5 then List.replicate (42 * q) hmX3
        else if c = 11 then List.replicate (42 * q) hmX4
        else []) := by
    rw [classBinSum_eq_sum]
    refine Finset.sum_congr rfl fun c _ ↦ congrArg nextFitCount (hm_block_filter_eq (42 * q) c)
  rw [hsum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, ↓reduceIte, Fin.reduceEq, Fin.reduceSucc, nextFitCount_nil,
    h1, h2, h3, h4]
  omega

private theorem hmWeight_canPack (N : ℕ) :
    CanPackInBins (Finset.univ : Finset (Fin (4 * N))) (tightHMWeight N) N := by
  classical
  rw [canPackInBins_iff]
  by_cases hN : N = 0
  · subst hN
    exact ⟨fun _ ↦ 0, fun j _ ↦ absurd j.2 (by omega), fun _ hb ↦ absurd hb (by omega)⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  refine ⟨fun j ↦ j.1 % N, fun j _ ↦ Nat.mod_lt j.1 hNpos, fun r hr ↦ ?_⟩
  let g : Fin 4 → Fin (4 * N) := fun t ↦ ⟨r + t.1 * N, by have := t.2; nlinarith⟩
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
    have hv : r + t₁.1 * N = r + t₂.1 * N := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hNpos (by omega))
  have hsub : (Finset.univ : Finset (Fin (4 * N))).filter (fun j ↦ j.1 % N = r) ⊆
      Finset.univ.image g := by
    intro j hj
    have hmod : j.1 % N = r := (Finset.mem_filter.1 hj).2
    have hdiv : j.1 / N < 4 := Nat.div_lt_of_lt_mul (by have := j.2; linarith)
    have hdm : (j.1 / N) * N + j.1 % N = j.1 := by rw [mul_comm]; exact Nat.div_add_mod j.1 N
    refine Finset.mem_image.2 ⟨⟨j.1 / N, hdiv⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp [g]
    omega
  have hle1 : ∑ j ∈ (Finset.univ : Finset (Fin (4 * N))).filter (fun j ↦ j.1 % N = r),
      tightHMWeight N j ≤ ∑ j ∈ Finset.univ.image g, tightHMWeight N j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (tightHMWeight_unit N j).nonneg
  rw [Finset.sum_image (fun a _ b _ hab ↦ hg_inj hab), Fin.sum_univ_four] at hle1
  have hw0 : tightHMWeight N (g 0) = hmX1 := by simp [tightHMWeight, g, hr]
  have hw1 : tightHMWeight N (g 1) = hmX2 := by
    have ha : ¬ (r + N < N) := by omega
    have hb : r + N < 2 * N := by omega
    simp [tightHMWeight, g, ha, hb]
  have hw2 : tightHMWeight N (g 2) = hmX3 := by
    have ha : ¬ (r + 2 * N < N) := by omega
    have hb : ¬ (r + 2 * N < 2 * N) := by omega
    have hc : r + 2 * N < 3 * N := by omega
    simp [tightHMWeight, g, ha, hb, hc]
  have hw3 : tightHMWeight N (g 3) = hmX4 := by
    have ha : ¬ (r + 3 * N < N) := by omega
    have hb : ¬ (r + 3 * N < 2 * N) := by omega
    have hc : ¬ (r + 3 * N < 3 * N) := by omega
    simp [tightHMWeight, g, ha, hb, hc]
  rw [hw0, hw1, hw2, hw3] at hle1
  linarith [hmX_sum_le_one]

private theorem tightHM_binBound {k : ℕ} (hk : 2 ≤ k) :
    let Np := 42 * (k * (k - 1))
    let Nh := 42 * k
    HasVertexBinBound (tightGraph k (4 * Np) (4 * Nh))
      (tightWeight (tightHMWeight Np) (tightHMWeight Nh)) (42 * k ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have h1 : k * (k - 1) + k = k ^ 2 := by
    have : k * (k - 1) + k = k * ((k - 1) + 1) := by ring
    rw [this, Nat.sub_add_cancel hk1, pow_two]
  exact tightGraph_hasVertexBinBound (hmWeight_canPack (42 * (k * (k - 1))))
    (hmWeight_canPack (42 * k)) (by omega) (by nlinarith)

/-- **Section 3.3 tightness for Algorithm 2 (HARMONIC₁₂)**: for every `k ≥ 2`, there is a finite
loopless multigraph with `m = 42 k²`, max simple degree `t = k`, unit edge weights, and a complete
duplicate-free arrival stream on which Algorithm 2 assigns color `142 k² - 71 k - 1` (requiring at
least `142 k² - 71 k` distinct colors). -/
theorem theorem_tightness_harmonic12 {k : ℕ} (hk : 2 ≤ k) :
    let Np := 42 * (k * (k - 1))
    let Nh := 42 * k
    let G := tightGraph k (4 * Np) (4 * Nh)
    let w := tightWeight (k := k) (nPair := 4 * Np) (nHub := 4 * Nh)
      (tightHMWeight Np) (tightHMWeight Nh)
    let arr := tightArrival k (4 * Np) (4 * Nh)
    G.IsLoopless ∧
      IsUnitEdgeWeight w ∧
      HasVertexBinBound G w (42 * k ^ 2) ∧
      HasMaxSimpleDegree G k ∧
      arr.Nodup ∧
      (∀ e, e ∈ arr) ∧
      ∃ e, onlineHarmonic12Coloring G w arr e = 142 * k ^ 2 - 71 * k - 1 := by
  classical
  have hk1 : 1 ≤ k := by omega
  let Np := 42 * (k * (k - 1))
  let Nh := 42 * k
  have hunit : IsUnitEdgeWeight
      (tightWeight (k := k) (nPair := 4 * Np) (nHub := 4 * Nh)
        (tightHMWeight Np) (tightHMWeight Nh)) :=
    tightWeight_isUnitEdgeWeight (tightHMWeight_unit Np) (tightHMWeight_unit Nh)
  refine ⟨tightGraph_isLoopless _ _ _, hunit, tightHM_binBound hk,
    tightGraph_hasMaxSimpleDegree hk _ _, tightArrival_nodup _ _ _, tightArrival_full _ _ _, ?_⟩
  have hBp := hm_block_count_eq (k * (k - 1))
  have hBh := hm_block_count_eq k
  rcases tightGraph_maxColor_achieved (k := k) (nPair := 4 * Np) (nHub := 4 * Nh)
    hk1 (tightHMWeight Np) (tightHMWeight Nh) harmonicClass (by rw [hBh]; omega) with ⟨e, he⟩
  refine ⟨e, ?_⟩
  change onlineColoring _ _ _ _ e = _
  rw [he, hBp, hBh]
  have hmul : 71 * (k * (k - 1)) + k * (71 * k) = 142 * k ^ 2 - 71 * k := by
    zify [hk1]
    have h142 : 71 * (k : ℤ) ≤ 142 * (k : ℤ) ^ 2 := by nlinarith
    have hnat : 71 * k ≤ 142 * k ^ 2 := by exact_mod_cast h142
    zify [hnat]
    ring
  rw [hmul]

/-- Asymptotic tightness limit for Algorithm 2: `t(k) / m(k) → 0` while the realized color-count
ratio `(142 k² - 71 k) / (42 k²) → 71 / 21 ≈ 3.38095 > 3.38`. -/
theorem corollary_tightness_harmonic12_ratio :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((42 * k ^ 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((142 * k ^ 2 - 71 * k : ℕ) : ℝ) / ((42 * k ^ 2 : ℕ) : ℝ))
        Filter.atTop (nhds ((71 : ℝ) / 21)) ∧
      (338 : ℝ) / 100 < (71 : ℝ) / 21 := by
  have hinv := tendsto_one_div_nat_zero
  have ht :
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((42 * k ^ 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / 42 * ((1 : ℝ) / (k : ℝ)))
        Filter.atTop (nhds ((1 : ℝ) / 42 * 0)) := tendsto_const_nhds.mul hinv
    simp only [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  refine ⟨ht, ?_, by norm_num⟩
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ (71 : ℝ) / 21 - (71 : ℝ) / 42 * ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (nhds ((71 : ℝ) / 21 - (71 : ℝ) / 42 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hle : 71 * k ≤ 142 * k ^ 2 := by nlinarith
  rw [Nat.cast_sub hle]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast
  field_simp
  ring

/-- **Section 3.3 formalization note (`main.tex:301,310`)**: because Algorithm 2 uses at most
`(782 / 231) m + 24 t` colors and `782 / 231 < 3386 / 1000 = 1.693 * 2`, no sequence of instances
with `t(k) = o(m(k))` can attain a realized color ratio of `3.386` (or `3.39`) under HARMONIC₁₂:
every edge color eventually satisfies `(col + 1) / m(k) < 3.386`. -/
theorem theorem_harmonic12_ratio_lt_3386 {m t : ℕ → ℕ}
    (hm_pos : ∀ k, 0 < m k)
    (ht_o : Filter.Tendsto (fun k ↦ (t k : ℝ) / (m k : ℝ)) Filter.atTop (nhds 0)) :
    ∀ᶠ k in Filter.atTop,
      ∀ {V E : Type u} [Fintype V] [Fintype E]
        (G : Combinatorics.Multigraph V E) (_hloop : G.IsLoopless)
        (w : E → ℝ) (_hw : IsUnitEdgeWeight w)
        (_hm : HasVertexBinBound G w (m k)) (_ht : HasMaxSimpleDegree G (t k))
        (arr : List E) (_hnd : arr.Nodup) (_hfull : ∀ e : E, e ∈ arr) (e : E),
        (((onlineHarmonic12Coloring G w arr e : ℝ) + 1) / (m k : ℝ)) < (3386 : ℝ) / 1000 := by
  have hlim : Filter.Tendsto
      (fun k ↦ (782 : ℝ) / 231 + 24 * ((t k : ℝ) / (m k : ℝ)))
      Filter.atTop (nhds ((782 : ℝ) / 231 + 24 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ht_o)
  simp only [mul_zero, add_zero] at hlim
  have hev : ∀ᶠ k in Filter.atTop,
      (782 : ℝ) / 231 + 24 * ((t k : ℝ) / (m k : ℝ)) < (3386 : ℝ) / 1000 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with k hk V E _ _ G hloop w hw hm ht arr hnd hfull e
  have hbound := (theorem_onlineHarmonic12_coloring hloop hw hm ht hnd hfull).2 e
  have hm_r : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.2 (hm_pos k)
  have hdiv : ((onlineHarmonic12Coloring G w arr e : ℝ) + 1) / (m k : ℝ) ≤
      (782 : ℝ) / 231 + 24 * ((t k : ℝ) / (m k : ℝ)) := by
    rw [div_le_iff₀ hm_r]
    have hne : (m k : ℝ) ≠ 0 := ne_of_gt hm_r
    have hrewrite : ((782 : ℝ) / 231 + 24 * ((t k : ℝ) / (m k : ℝ))) * (m k : ℝ) =
        (782 : ℝ) / 231 * (m k : ℝ) + 24 * (t k : ℝ) := by
      field_simp
    linarith
  exact lt_of_le_of_lt hdiv hk

end Papers.arxiv_2012_15056
