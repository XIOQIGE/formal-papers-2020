module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2011_15010.OddMiddleTrials

import Mathlib.Tactic.Ring

/-!
# Odd Middle Case: Modulo-3 Bound, General Congruence Family, and Asymptotic Slope

This module formalizes the remaining upper-bound constructions and asymptotic slope for
$\alpha(k, 2k + 1)$ from Section 3.2 and Section 4 of Chengcheng Yang's *A Problem of Erd\"{o}s
Concerning Lattice Cubes* (`arXiv:2011.15010`), under standard Lean axioms: the $(a - 1) \times a$
path block $Q_a$ and its column-expansion properties, the modulo-$3$ upper bound
$\alpha(k, 2k + 1) \le (10k + C_{k \bmod 3}) / 3$ together with the concrete specializations at
$k = 19, 20, 21$ refuting optimality of the Trial 2 formula, the general-$a$ linear upper-bound
family $\alpha(k, 2k + 1) \le ((3a + 1)k + C_a(k \bmod a)) / a$, the submatrix lower bound
$3k + 1 \le \alpha(k, 2k + 1)$ for $k \ge 2$, and the asymptotic ratio
$\lim_{k \to \infty} \alpha(k, 2k + 1) / k = 3$.

## Main declarations

* `Papers.arxiv_2011_15010.pathBlock`, `onesCount_pathBlock`, `card_nonnull_cols_pathBlock`,
  `card_endCols_union_nonnull_cols_pathBlock`: the $(a - 1) \times a$ path $\{0, 1\}$-matrix $Q_a$
  and its standard and endpoint-enhanced column-expansion bounds.
* `Papers.arxiv_2011_15010.trial3Mod3Matrix`, `alpha_odd_mid_le_trial3_mod3`, `alpha_19_39_le`,
  `alpha_20_41_le`, `alpha_21_43_le`: the modulo-$3$ block construction, upper bound on
  $\alpha(k, 2k + 1)$, and specializations $\alpha(19, 39) \le 71$, $\alpha(20, 41) \le 75$, and
  $\alpha(21, 43) \le 78$.
* `Papers.arxiv_2011_15010.trialGenMatrix`, `trialGenConst`, `alpha_odd_mid_le_general_trial`,
  `alpha_odd_mid_cast_le_general_trial`: the general-$a$ construction and congruence-class upper
  bounds on $\alpha(k, 2k + 1)$ in $\mathbb{N}$ and $\mathbb{R}$.
* `Papers.arxiv_2011_15010.alpha_le_alpha_succ`, `three_mul_add_one_le_alpha_odd_mid`,
  `tendsto_alpha_odd_mid_div_atTop`: monotonicity of $\alpha(k, n)$ in $n$, lower bound
  $3k + 1 \le \alpha(k, 2k + 1)$, and asymptotic slope
  $\lim_{k \to \infty} \alpha(k, 2k + 1) / k = 3$.

## Source correspondence

* `part2.tex` (lines 319--488): counterexamples
  at $k = 19, 20, 21$ to the Trial 2 formula and the modulo-$3$ upper bound on $\alpha(k, 2k + 1)$.
* `part2.tex` (lines 490--548) and
  `conclusion.tex` (lines 26--40): path block $Q_a$, general-$a$
  upper bound $((3a + 1)k + C) / a$, and asymptotic behavior of $\alpha(k, 2k + 1)$.

## Formalization Notes

* In the final theorem of Section 3.2 (`part2.tex`, line 497; repeated in `conclusion.tex`,
  line 39), the prose concludes from the upper-bound family
  $\alpha(k, 2k + 1) \le ((3a + 1)k + C_a(k \bmod a)) / a$ (for every fixed $a \ge 1$) that
  $\alpha(k, 2k + 1)$ converges to $3k$ plus a constant as $k \to \infty$. Because $C_a$ grows with
  $a$, the family of linear bounds of slopes $3 + 1 / a$ establishes the asymptotic ratio
  $\lim_{k \to \infty} \alpha(k, 2k + 1) / k = 3$ (formalized here as
  `tendsto_alpha_odd_mid_div_atTop`), whereas the additive difference $\alpha(k, 2k + 1) - 3k$ is
  unbounded as $k \to \infty$ (formalized in `OddMiddleLowerBound.lean`).
-/

public section

namespace Papers.arxiv_2011_15010

open scoped Finset Matrix

/-! ## Path Block $Q_a$ and Column Expansion -/

section PathBlock

/-- The $(a - 1) \times a$ path $\{0, 1\}$-matrix $Q_a$, with $1$s at $(i, i)$ and $(i, i + 1)$ for
each $0 \le i < a - 1$. -/
def pathBlock (a : ℕ) : Matrix (Fin (a - 1)) (Fin a) ℕ :=
  Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0

/-- Definitional unfolding of `pathBlock`. -/
lemma pathBlock_def (a : ℕ) :
    pathBlock a = Matrix.of fun i j ↦ if j.1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0 := by rfl

/-- Entrywise formula for `pathBlock`. -/
@[simp, grind =]
lemma pathBlock_apply (a : ℕ) (i : Fin (a - 1)) (j : Fin a) :
    pathBlock a i j = if j.1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0 := by rfl

/-- `pathBlock a` is a $\{0, 1\}$-matrix for every $a$. -/
lemma isZeroOneMatrix_pathBlock (a : ℕ) : IsZeroOneMatrix (pathBlock a) := by
  intro i j; rw [pathBlock_apply]; split_ifs <;> simp

/-- Every row of `pathBlock a` has sum `2`. -/
lemma rowSum_pathBlock {a : ℕ} (i : Fin (a - 1)) :
    rowSum (pathBlock a) i = 2 := by
  rw [rowSum_def]
  let j₀ : Fin a := ⟨i.1, by have := i.2; omega⟩
  let j₁ : Fin a := ⟨i.1 + 1, by have := i.2; omega⟩
  have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  rw [Finset.sum_eq_add j₀ j₁ hne]
  · simp [j₀, j₁]
  · intro j _ hj
    have h0 : j.1 ≠ i.1 := fun h ↦ hj.1 (Fin.ext h)
    have h1 : j.1 ≠ i.1 + 1 := fun h ↦ hj.2 (Fin.ext h)
    simp [h0, h1]
  · simp
  · simp

/-- Total number of `1`s in `pathBlock a` equals `2 * (a - 1)`. -/
lemma onesCount_pathBlock (a : ℕ) : onesCount (pathBlock a) = 2 * (a - 1) := by
  rw [onesCount_eq_sum_rowSum (isZeroOneMatrix_pathBlock a)]
  simp [rowSum_pathBlock, mul_comm]

/-- Non-empty row subsets in `pathBlock a` expand by at least `+ 1` column: for $1 \le |S|$, the
rows in $S$ span at least $|S| + 1$ non-null columns. -/
lemma card_nonnull_cols_pathBlock {a : ℕ} {S : Finset (Fin (a - 1))} (hS : 1 ≤ #S) :
    #S + 1 ≤ #(Finset.univ.filter (fun j : Fin a ↦ ∃ i ∈ S, pathBlock a i j ≠ 0)) := by
  let imax := S.max' (Finset.card_pos.mp hS)
  have himax : imax ∈ S := Finset.max'_mem S (Finset.card_pos.mp hS)
  let emb : Fin (a - 1) → Fin a := fun i ↦ ⟨i.1, by have := i.2; omega⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let jtop : Fin a := ⟨imax.1 + 1, by have := imax.2; omega⟩
  have hjtop_not : jtop ∉ S.image emb := by
    rw [Finset.mem_image]
    rintro ⟨i, hiS, hij⟩
    have hle : i.1 ≤ imax.1 := Finset.le_max' S i hiS
    have hv := congrArg Fin.val hij
    dsimp [emb, jtop] at hv; omega
  have hsub : insert jtop (S.image emb) ⊆
      Finset.univ.filter (fun j : Fin a ↦ ∃ i ∈ S, pathBlock a i j ≠ 0) := by
    intro j hj
    rw [Finset.mem_insert, Finset.mem_image] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    rcases hj with rfl | ⟨i, hiS, rfl⟩
    · exact ⟨imax, himax, by simp [jtop]⟩
    · exact ⟨i, hiS, by simp [emb]⟩
  calc #S + 1 = #(insert jtop (S.image emb)) := by
        rw [Finset.card_insert_of_notMem hjtop_not, Finset.card_image_of_injective _ hemb_inj]
    _ ≤ #(Finset.univ.filter (fun j : Fin a ↦ ∃ i ∈ S, pathBlock a i j ≠ 0)) :=
        Finset.card_le_card hsub

/-- Endpoint-enhanced column expansion for `pathBlock a`: when both endpoint columns `0` and
`a - 1` are already covered ($2 \le a$), any non-full subset $S$ of rows ($|S| \le a - 2$) yields
at least $|S| + 2$ covered columns in total. -/
lemma card_endCols_union_nonnull_cols_pathBlock {a : ℕ} (ha : 2 ≤ a)
    {S : Finset (Fin (a - 1))} (hS : #S ≤ a - 2) :
    #S + 2 ≤ #(({⟨0, by omega⟩, ⟨a - 1, by omega⟩} : Finset (Fin a)) ∪
      Finset.univ.filter (fun j : Fin a ↦ ∃ i ∈ S, pathBlock a i j ≠ 0)) := by
  let endCols : Finset (Fin a) := {⟨0, by omega⟩, ⟨a - 1, by omega⟩}
  let N := Finset.univ.filter (fun j : Fin a ↦ ∃ i ∈ S, pathBlock a i j ≠ 0)
  let M := endCols ∪ N
  change #S + 2 ≤ #M
  by_cases hS0 : #S = 0
  · have hne : (⟨0, by omega⟩ : Fin a) ≠ ⟨a - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    calc #S + 2 = 2 := by omega
      _ = #endCols := (Finset.card_pair hne).symm
      _ ≤ #M := Finset.card_le_card Finset.subset_union_left
  · have hcompl : 0 < #(Sᶜ) := by rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨i₀, hi₀c⟩ := Finset.card_pos.mp hcompl
    have hi₀ : i₀ ∉ S := Finset.mem_compl.mp hi₀c
    let SL := S.filter (fun i : Fin (a - 1) ↦ i.1 < i₀.1)
    let SR := S.filter (fun i : Fin (a - 1) ↦ i₀.1 < i.1)
    have hSR_eq : S.filter (fun i : Fin (a - 1) ↦ ¬ i.1 < i₀.1) = SR := by
      ext i; simp only [SR, Finset.mem_filter, not_lt]
      exact ⟨fun ⟨hiS, hge⟩ ↦ ⟨hiS, lt_of_le_of_ne hge fun h ↦ hi₀ (Fin.ext h.symm ▸ hiS)⟩,
        fun ⟨hiS, hgt⟩ ↦ ⟨hiS, hgt.le⟩⟩
    have hS_part : #SL + #SR = #S := by
      have hp := Finset.card_filter_add_card_filter_not (fun i : Fin (a - 1) ↦ i.1 < i₀.1) (s := S)
      rw [hSR_eq] at hp; exact hp
    let ML := M.filter (fun j : Fin a ↦ j.1 ≤ i₀.1)
    let MR := M.filter (fun j : Fin a ↦ ¬ j.1 ≤ i₀.1)
    have hM_part : #ML + #MR = #M :=
      Finset.card_filter_add_card_filter_not (fun j : Fin a ↦ j.1 ≤ i₀.1) (s := M)
    have hML : #SL + 1 ≤ #ML := by
      by_cases hSL0 : #SL = 0
      · have hmem : (⟨0, by omega⟩ : Fin a) ∈ ML :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp [endCols]), Nat.zero_le _⟩
        have := Finset.card_pos.mpr ⟨(⟨0, by omega⟩ : Fin a), hmem⟩; omega
      · let imax := SL.max' (Finset.card_pos.mp (by omega))
        have himax : imax ∈ SL := Finset.max'_mem SL (Finset.card_pos.mp (by omega))
        have himax_lt : imax.1 < i₀.1 := (Finset.mem_filter.mp himax).2
        let emb₀ : Fin (a - 1) → Fin a := fun i ↦ ⟨i.1, by have := i.2; omega⟩
        have hemb₀_inj : Function.Injective emb₀ := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
        let jtop : Fin a := ⟨imax.1 + 1, by have := i₀.2; omega⟩
        have hjtop_not : jtop ∉ SL.image emb₀ := by
          rw [Finset.mem_image]; rintro ⟨i, hiSL, hij⟩
          have hle : i.1 ≤ imax.1 := Finset.le_max' SL i hiSL
          have hv := congrArg Fin.val hij; dsimp [emb₀, jtop] at hv; omega
        have hsub : insert jtop (SL.image emb₀) ⊆ ML := by
          intro j hj; rw [Finset.mem_insert, Finset.mem_image] at hj
          rcases hj with rfl | ⟨i, hiSL, rfl⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, imax, (Finset.mem_filter.mp himax).1, by simp [jtop]⟩),
              by dsimp [jtop]; omega⟩
          · obtain ⟨hiS, hilt⟩ := Finset.mem_filter.mp hiSL
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, i, hiS, by simp [emb₀]⟩), by dsimp [emb₀]; omega⟩
        calc #SL + 1 = #(insert jtop (SL.image emb₀)) := by
              rw [Finset.card_insert_of_notMem hjtop_not,
                Finset.card_image_of_injective _ hemb₀_inj]
          _ ≤ #ML := Finset.card_le_card hsub
    have hMR : #SR + 1 ≤ #MR := by
      by_cases hSR0 : #SR = 0
      · have hmem : (⟨a - 1, by omega⟩ : Fin a) ∈ MR :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp [endCols]),
            by dsimp; have := i₀.2; omega⟩
        have := Finset.card_pos.mpr ⟨(⟨a - 1, by omega⟩ : Fin a), hmem⟩; omega
      · let imin := SR.min' (Finset.card_pos.mp (by omega))
        have himin : imin ∈ SR := Finset.min'_mem SR (Finset.card_pos.mp (by omega))
        have himin_gt : i₀.1 < imin.1 := (Finset.mem_filter.mp himin).2
        let emb₁ : Fin (a - 1) → Fin a := fun i ↦ ⟨i.1 + 1, by have := i.2; omega⟩
        have hemb₁_inj : Function.Injective emb₁ := by
          intro x y h
          have hv := congrArg Fin.val h; dsimp [emb₁] at hv; exact Fin.ext (by omega)
        let jbot : Fin a := ⟨imin.1, by have := imin.2; omega⟩
        have hjbot_not : jbot ∉ SR.image emb₁ := by
          rw [Finset.mem_image]; rintro ⟨i, hiSR, hij⟩
          have hge : imin.1 ≤ i.1 := Finset.min'_le SR i hiSR
          have hv := congrArg Fin.val hij; dsimp [emb₁, jbot] at hv; omega
        have hsub : insert jbot (SR.image emb₁) ⊆ MR := by
          intro j hj; rw [Finset.mem_insert, Finset.mem_image] at hj
          rcases hj with rfl | ⟨i, hiSR, rfl⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, imin, (Finset.mem_filter.mp himin).1, by simp [jbot]⟩),
              by dsimp [jbot]; omega⟩
          · obtain ⟨hiS, higt⟩ := Finset.mem_filter.mp hiSR
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, i, hiS, by simp [emb₁]⟩), by dsimp [emb₁]; omega⟩
        calc #SR + 1 = #(insert jbot (SR.image emb₁)) := by
              rw [Finset.card_insert_of_notMem hjbot_not,
                Finset.card_image_of_injective _ hemb₁_inj]
          _ ≤ #MR := Finset.card_le_card hsub
    omega

end PathBlock

/-! ## Unified Path-Block and $3$-Regular Expansion Assembly -/

section UnifiedAssembly

private def trial1Off1 (m g : ℕ) : ℕ :=
  if g = 0 then 1
  else if g = 1 then 0
  else if g + 2 < m then g - 2
  else if g + 2 = m then m - 4
  else m - 3

private def trial1Off2 (m g : ℕ) : ℕ :=
  if g = 0 then 2
  else if g = 1 then 3
  else if g + 2 < m then g + 2
  else if g + 2 = m then m - 1
  else m - 2

private lemma trial1Off1_lt {m : ℕ} (hm : 4 ≤ m) (g : Fin m) : trial1Off1 m g.1 < m := by
  unfold trial1Off1; have := g.2; split_ifs <;> omega

private lemma trial1Off2_lt {m : ℕ} (hm : 4 ≤ m) (g : Fin m) : trial1Off2 m g.1 < m := by
  unfold trial1Off2; have := g.2; split_ifs <;> omega

private lemma trial1Off_distinct {m : ℕ} (hm : 4 ≤ m) (g : Fin m) :
    trial1Off1 m g.1 ≠ g.1 ∧ trial1Off2 m g.1 ≠ g.1 ∧ trial1Off1 m g.1 ≠ trial1Off2 m g.1 := by
  unfold trial1Off1 trial1Off2; have := g.2; split_ifs <;> omega

private lemma trial1Block_eq_one_iff_off {m : ℕ} (hm : 4 ≤ m) (r g : Fin m) :
    trial1Block m r g = 1 ↔
      r.1 = trial1Off1 m g.1 ∨ r.1 = g.1 ∨ r.1 = trial1Off2 m g.1 := by
  rw [trial1Block_symm hm r g, trial1Block_apply]
  unfold trial1Off1 trial1Off2
  have := g.2; have := r.2
  split_ifs <;> simp_all <;> omega

private def pathP2Rows (m a : ℕ) (lastReduced : Bool) : ℕ :=
  if lastReduced then m * (a - 1) - 1 else m * (a - 1)

private def pathP2Cols (m a : ℕ) (lastReduced : Bool) : ℕ :=
  if lastReduced then m * a - 1 else m * a

private def grpCols (m a : ℕ) (lastReduced : Bool) (g : Fin m) : ℕ :=
  if lastReduced ∧ g.1 + 1 = m then a - 1 else a

private abbrev grpRows (m a : ℕ) (lastReduced : Bool) (g : Fin m) : ℕ :=
  grpCols m a lastReduced g - 1

private lemma pathP2Cols_eq_add {m a : ℕ} (hm : 1 ≤ m) (ha : 3 ≤ a) (lastReduced : Bool) :
    pathP2Cols m a lastReduced = pathP2Rows m a lastReduced + m := by
  have hmul : m * (a - 1) + m = m * a := by
    rw [← Nat.mul_add_one, show a - 1 + 1 = a by omega]
  have hpos : 1 ≤ m * (a - 1) := Nat.mul_pos hm (by omega)
  unfold pathP2Cols pathP2Rows; cases lastReduced <;> simp <;> omega

private lemma sum_grpRows {m a : ℕ} (hm : 1 ≤ m) (ha : 3 ≤ a) (lastReduced : Bool) :
    (∑ g : Fin m, grpRows m a lastReduced g) = pathP2Rows m a lastReduced := by
  unfold grpRows grpCols pathP2Rows
  cases lastReduced
  · simp
  · let glast : Fin m := ⟨m - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ glast)]
    have hlast : (if true = true ∧ glast.1 + 1 = m then a - 1 else a) - 1 = a - 2 := by
      dsimp [glast]; rw [ite_eq_left ⟨rfl, by omega⟩]; omega
    have hrest : ∀ g ∈ Finset.univ.erase glast,
        (if true = true ∧ g.1 + 1 = m then a - 1 else a) - 1 = a - 1 := by
      intro g hg
      have hne : g.1 ≠ m - 1 := fun h ↦ Finset.ne_of_mem_erase hg (Fin.ext h)
      rw [ite_eq_right (by have := g.2; simp; omega)]
    rw [hlast, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ glast), Finset.card_fin, smul_eq_mul]
    have hmul : (m - 1) * (a - 1) + (a - 1) = m * (a - 1) := by
      rw [← Nat.add_one_mul, show m - 1 + 1 = m by omega]
    simp only [↓reduceIte]; omega

private lemma grpRow_offset_lt {m a : ℕ} (ha : 3 ≤ a) {lastReduced : Bool} (g : Fin m)
    (u : Fin (grpRows m a lastReduced g)) :
    g.1 * (a - 1) + u.1 < pathP2Rows m a lastReduced := by
  have h1 : g.1 * (a - 1) + (a - 1) ≤ m * (a - 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (a - 1) g.2
  have hu := u.2; unfold grpRows grpCols at hu; unfold pathP2Rows
  cases lastReduced
  · simp at hu ⊢; omega
  · simp only [true_and, ↓reduceIte] at hu ⊢
    by_cases hgm : g.1 + 1 = m
    · rw [ite_eq_left hgm] at hu; omega
    · rw [ite_eq_right hgm] at hu
      have h2 : (g.1 + 2) * (a - 1) ≤ m * (a - 1) :=
        Nat.mul_le_mul_right (a - 1) (by have := g.2; omega)
      rw [Nat.add_mul] at h2; omega

private lemma grpCol_offset_lt {m a : ℕ} (ha : 3 ≤ a) {lastReduced : Bool} (g : Fin m)
    (v : Fin (grpCols m a lastReduced g)) :
    g.1 * a + v.1 < pathP2Cols m a lastReduced := by
  have h1 : g.1 * a + a ≤ m * a := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right a g.2
  have hv := v.2; unfold grpCols at hv; unfold pathP2Cols
  cases lastReduced
  · simp at hv ⊢; omega
  · simp only [true_and, ↓reduceIte] at hv ⊢
    by_cases hgm : g.1 + 1 = m
    · rw [ite_eq_left hgm] at hv; omega
    · rw [ite_eq_right hgm] at hv
      have h2 : (g.1 + 2) * a ≤ m * a := Nat.mul_le_mul_right a (by have := g.2; omega)
      rw [Nat.add_mul] at h2; omega

private lemma div_lt_of_lt_pathP2Rows {m a x : ℕ} {lastReduced : Bool}
    (hx : x < pathP2Rows m a lastReduced) : x / (a - 1) < m := by
  have hlt : x < m * (a - 1) := by unfold pathP2Rows at hx; split_ifs at hx <;> omega
  by_contra! hge
  have hle : m * (a - 1) ≤ x :=
    (Nat.mul_le_mul_right (a - 1) hge).trans (Nat.div_mul_le_self x (a - 1))
  omega

private lemma mod_lt_grpRows_of_lt_pathP2Rows {m a x : ℕ} (ha : 3 ≤ a) {lastReduced : Bool}
    (hx : x < pathP2Rows m a lastReduced) :
    x % (a - 1) < grpRows m a lastReduced ⟨x / (a - 1), div_lt_of_lt_pathP2Rows hx⟩ := by
  have hmod : x % (a - 1) < a - 1 := Nat.mod_lt x (by omega)
  have hdiv_eq := Nat.div_add_mod x (a - 1)
  unfold grpRows grpCols; dsimp; unfold pathP2Rows at hx
  cases lastReduced
  · simp; omega
  · simp only [true_and, ↓reduceIte] at hx ⊢
    split_ifs with hgm
    · have hm1 : (a - 1) * (x / (a - 1)) + (a - 1) = m * (a - 1) := by
        rw [Nat.mul_comm, ← Nat.add_one_mul, hgm]
      omega
    · omega

private lemma div_lt_of_lt_pathP2Cols {m a y : ℕ} {lastReduced : Bool}
    (hy : y < pathP2Cols m a lastReduced) : y / a < m := by
  have hlt : y < m * a := by unfold pathP2Cols at hy; split_ifs at hy <;> omega
  by_contra! hge
  have hle : m * a ≤ y := (Nat.mul_le_mul_right a hge).trans (Nat.div_mul_le_self y a)
  omega

private lemma mod_lt_grpCols_of_lt_pathP2Cols {m a y : ℕ} (ha : 3 ≤ a) {lastReduced : Bool}
    (hy : y < pathP2Cols m a lastReduced) :
    y % a < grpCols m a lastReduced ⟨y / a, div_lt_of_lt_pathP2Cols hy⟩ := by
  have hmod : y % a < a := Nat.mod_lt y (by omega)
  have hdiv_eq := Nat.div_add_mod y a
  unfold grpCols; dsimp; unfold pathP2Cols at hy
  cases lastReduced
  · simp; omega
  · simp only [true_and, ↓reduceIte] at hy ⊢
    split_ifs with hgm
    · have hm1 : a * (y / a) + a = m * a := by rw [Nat.mul_comm, ← Nat.add_one_mul, hgm]
      omega
    · omega

private def p3LocCol (rv m a : ℕ) (lastReduced : Bool) (g : Fin m) : ℕ :=
  if rv = trial1Off1 m g.1 then 0
  else if rv = g.1 then 1
  else grpCols m a lastReduced g - 1

private lemma p3LocCol_lt_grpCols (rv m : ℕ) {a : ℕ} (ha : 3 ≤ a) (lastReduced : Bool)
    (g : Fin m) : p3LocCol rv m a lastReduced g < grpCols m a lastReduced g := by
  unfold p3LocCol grpCols; split_ifs <;> omega

private lemma p3LocCol_lt_a (rv m : ℕ) {a : ℕ} (ha : 3 ≤ a) (lastReduced : Bool)
    (g : Fin m) : p3LocCol rv m a lastReduced g < a := by
  unfold p3LocCol grpCols; split_ifs <;> omega

/-- Unified parametric $(n \times n)$ $\{0, 1\}$-matrix combining a $d \times d$ diagonal block
(with an optional extra `1` at $(d - 1, d - 2)$), $m$ diagonal path blocks of width $a$ (with the
last block optionally shortened by `1`), and $m$ bottom rows guided by `trial1Block m`. -/
private def mkPathTrialMatrix (n d m a : ℕ) (extraOne lastReduced : Bool) :
    Matrix (Fin n) (Fin n) ℕ :=
  let rP2 := pathP2Rows m a lastReduced
  let cP2 := pathP2Cols m a lastReduced
  Matrix.of fun i j ↦
    if i.1 < d then
      if j.1 = i.1 ∨ (extraOne ∧ i.1 + 1 = d ∧ j.1 + 2 = d) then 1 else 0
    else if i.1 < d + rP2 then
      if j.1 < d ∨ d + cP2 ≤ j.1 then 0
      else
        let u := i.1 - d
        let v := j.1 - d
        if u / (a - 1) = v / a ∧ (v % a = u % (a - 1) ∨ v % a = u % (a - 1) + 1) then 1 else 0
    else
      if j.1 < d ∨ d + cP2 ≤ j.1 ∨ d + rP2 + m ≤ i.1 then 0
      else
        let r := i.1 - (d + rP2)
        let v := j.1 - d
        let g := v / a
        let lc := v % a
        let w := if lastReduced ∧ g + 1 = m then a - 1 else a
        if (lc = 0 ∧ r = trial1Off1 m g) ∨ (lc = 1 ∧ r = g) ∨
            (lc + 1 = w ∧ r = trial1Off2 m g) then 1 else 0

private lemma isZeroOneMatrix_mkPathTrialMatrix (n d m a : ℕ) (extraOne lastReduced : Bool) :
    IsZeroOneMatrix (mkPathTrialMatrix n d m a extraOne lastReduced) := by
  intro i j; dsimp [mkPathTrialMatrix]; split_ifs <;> simp

private lemma onesCount_mkPathTrialMatrix {n d m a : ℕ} {extraOne lastReduced : Bool}
    (ha : 3 ≤ a) (hm : 4 ≤ m) (hd : extraOne = true → 2 ≤ d)
    (hn_row : d + pathP2Rows m a lastReduced + m = n)
    (hn_col : d + pathP2Cols m a lastReduced = n) :
    onesCount (mkPathTrialMatrix n d m a extraOne lastReduced) =
      (if extraOne then d + 1 else d) + 2 * pathP2Rows m a lastReduced + 3 * m := by
  let A := mkPathTrialMatrix n d m a extraOne lastReduced
  rw [onesCount_eq_sum_rowSum (isZeroOneMatrix_mkPathTrialMatrix n d m a extraOne lastReduced)]
  let f : ℕ → ℕ := fun x ↦ if hx : x < n then rowSum A ⟨x, hx⟩ else 0
  have hf_sum : (∑ i : Fin n, rowSum A i) = ∑ x ∈ Finset.range n, f x := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
  rw [hf_sum, ← hn_row, Finset.sum_range_add, Finset.sum_range_add]
  have hs1 : (∑ x ∈ Finset.range d, f x) = if extraOne then d + 1 else d := by
    cases extraOne
    · trans ∑ _x ∈ Finset.range d, 1
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx; dsimp [f]; rw [dite_eq_left (by omega), rowSum_def]
        rw [Finset.sum_eq_single ⟨x, by omega⟩]
        · dsimp [A, mkPathTrialMatrix]; rw [ite_eq_left hx]; simp
        · intro j _ hj
          have hne : j.1 ≠ x := fun h ↦ hj (Fin.ext h)
          dsimp [A, mkPathTrialMatrix]; rw [ite_eq_left hx]; simp [hne]
        · simp
      · simp
    · have hd2 : 2 ≤ d := hd rfl
      rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ]
      have hinit : (∑ x ∈ Finset.range (d - 1), f x) = d - 1 := by
        trans ∑ _x ∈ Finset.range (d - 1), 1
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_range] at hx; dsimp [f]; rw [dite_eq_left (by omega), rowSum_def]
          rw [Finset.sum_eq_single ⟨x, by omega⟩]
          · dsimp [A, mkPathTrialMatrix]; rw [ite_eq_left (by omega)]; simp
          · intro j _ hj
            have hne : j.1 ≠ x := fun h ↦ hj (Fin.ext h)
            have hnot : x + 1 ≠ d := by omega
            dsimp [A, mkPathTrialMatrix]; rw [ite_eq_left (by omega)]; simp [hne, hnot]
          · simp
        · simp
      have hlast_row : f (d - 1) = 2 := by
        dsimp [f]; rw [dite_eq_left (by omega), rowSum_def]
        let j₀ : Fin n := ⟨d - 2, by omega⟩
        let j₁ : Fin n := ⟨d - 1, by omega⟩
        have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]; omega
        have hv0 : A ⟨d - 1, by omega⟩ j₀ = 1 := by
          dsimp [A, mkPathTrialMatrix, j₀]
          rw [ite_eq_left (by omega), ite_eq_left (Or.inr ⟨rfl, by omega, by omega⟩)]
        have hv1 : A ⟨d - 1, by omega⟩ j₁ = 1 := by
          dsimp [A, mkPathTrialMatrix, j₁]
          rw [ite_eq_left (by omega), ite_eq_left (Or.inl rfl)]
        rw [Finset.sum_eq_add j₀ j₁ hne]
        · rw [hv0, hv1]
        · intro j _ hj
          have h0 : j.1 + 2 ≠ d := fun h ↦ hj.1 (Fin.ext (by dsimp [j₀]; omega))
          have h1 : j.1 ≠ d - 1 := fun h ↦ hj.2 (Fin.ext h)
          dsimp [A, mkPathTrialMatrix]
          rw [ite_eq_left (by omega), ite_eq_right (by simp [h0, h1])]
        · simp
        · simp
      rw [hinit, hlast_row]; rfl
  have hs2 : (∑ u ∈ Finset.range (pathP2Rows m a lastReduced), f (d + u)) =
      2 * pathP2Rows m a lastReduced := by
    trans ∑ _u ∈ Finset.range (pathP2Rows m a lastReduced), 2
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu; dsimp [f]; rw [dite_eq_left (by omega), rowSum_def]
      let g : Fin m := ⟨u / (a - 1), div_lt_of_lt_pathP2Rows hu⟩
      let lr : Fin (grpRows m a lastReduced g) :=
        ⟨u % (a - 1), mod_lt_grpRows_of_lt_pathP2Rows ha hu⟩
      have hg_val : g.1 = u / (a - 1) := rfl
      have hlr_val : lr.1 = u % (a - 1) := rfl
      have hlr_lt0 : lr.1 < grpCols m a lastReduced g := by
        have := lr.2; unfold grpRows at this; omega
      have hlr_lt1 : lr.1 + 1 < grpCols m a lastReduced g := by
        have := lr.2; unfold grpRows at this
        have hpos : 2 ≤ grpCols m a lastReduced g := by unfold grpCols; split_ifs <;> omega
        omega
      have hv0_lt : g.1 * a + lr.1 < pathP2Cols m a lastReduced :=
        grpCol_offset_lt ha g ⟨lr.1, hlr_lt0⟩
      have hv1_lt : g.1 * a + (lr.1 + 1) < pathP2Cols m a lastReduced :=
        grpCol_offset_lt ha g ⟨lr.1 + 1, hlr_lt1⟩
      let j₀ : Fin n := ⟨d + (g.1 * a + lr.1), by omega⟩
      let j₁ : Fin n := ⟨d + (g.1 * a + (lr.1 + 1)), by omega⟩
      have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
      have hdiv0 : (g.1 * a + lr.1) / a = g.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < a),
          Nat.div_eq_of_lt (by have := lr.2; unfold grpRows grpCols at this; split_ifs at this <;>
            omega), zero_add]
      have hmod0 : (g.1 * a + lr.1) % a = lr.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by have := lr.2; unfold grpRows grpCols at this; split_ifs at this <;>
            omega)]
      have hdiv1 : (g.1 * a + (lr.1 + 1)) / a = g.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < a),
          Nat.div_eq_of_lt (by unfold grpCols at hlr_lt1; split_ifs at hlr_lt1 <;> omega), zero_add]
      have hmod1 : (g.1 * a + (lr.1 + 1)) % a = lr.1 + 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by unfold grpCols at hlr_lt1; split_ifs at hlr_lt1 <;> omega)]
      have sub_u : d + u - d = u := by omega
      have hv0_eval : A ⟨d + u, by omega⟩ j₀ = 1 := by
        have hc0 : ¬ (d + (g.1 * a + lr.1) < d ∨
            d + pathP2Cols m a lastReduced ≤ d + (g.1 * a + lr.1)) := by omega
        have sub_v0 : d + (g.1 * a + lr.1) - d = g.1 * a + lr.1 := by omega
        dsimp [A, mkPathTrialMatrix, j₀]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hc0]
        change (if (d + u - d) / (a - 1) = (d + (g.1 * a + lr.1) - d) / a ∧
          ((d + (g.1 * a + lr.1) - d) % a = (d + u - d) % (a - 1) ∨
            (d + (g.1 * a + lr.1) - d) % a = (d + u - d) % (a - 1) + 1) then 1 else 0) = 1
        rw [sub_u, sub_v0, hdiv0, hmod0, ← hg_val, ← hlr_val]; simp
      have hv1_eval : A ⟨d + u, by omega⟩ j₁ = 1 := by
        have hc1 : ¬ (d + (g.1 * a + (lr.1 + 1)) < d ∨
            d + pathP2Cols m a lastReduced ≤ d + (g.1 * a + (lr.1 + 1))) := by omega
        have sub_v1 : d + (g.1 * a + (lr.1 + 1)) - d = g.1 * a + (lr.1 + 1) := by omega
        dsimp [A, mkPathTrialMatrix, j₁]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hc1]
        change (if (d + u - d) / (a - 1) = (d + (g.1 * a + (lr.1 + 1)) - d) / a ∧
          ((d + (g.1 * a + (lr.1 + 1)) - d) % a = (d + u - d) % (a - 1) ∨
            (d + (g.1 * a + (lr.1 + 1)) - d) % a = (d + u - d) % (a - 1) + 1) then 1 else 0) = 1
        rw [sub_u, sub_v1, hdiv1, hmod1, ← hg_val, ← hlr_val]; simp
      rw [Finset.sum_eq_add j₀ j₁ hne]
      · rw [hv0_eval, hv1_eval]
      · intro j _ hj
        dsimp [A, mkPathTrialMatrix]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        split_ifs with hjc hmatch
        · rfl
        · exfalso
          rw [sub_u] at hmatch
          have hv_eq := Nat.div_add_mod (j.1 - d) a
          rw [Nat.mul_comm] at hv_eq
          have hg_eq : (j.1 - d) / a = g.1 := hmatch.1.symm.trans hg_val.symm
          rw [hg_eq] at hv_eq
          rcases hmatch.2 with hm0 | hm1
          · exact hj.1 (Fin.ext (by change j.1 = d + (g.1 * a + lr.1); rw [hlr_val]; omega))
          · exact hj.2 (Fin.ext (by change j.1 = d + (g.1 * a + (lr.1 + 1)); rw [hlr_val]; omega))
        · rfl
      · simp
      · simp
    · simp [mul_comm]
  have hs3 : (∑ rv ∈ Finset.range m, f (d + pathP2Rows m a lastReduced + rv)) = 3 * m := by
    trans ∑ _r ∈ Finset.range m, 3
    · refine Finset.sum_congr rfl fun rv hrv ↦ ?_
      rw [Finset.mem_range] at hrv
      let r : Fin m := ⟨rv, hrv⟩
      dsimp [f]; rw [dite_eq_left (by omega),
        rowSum_eq_card_filter (isZeroOneMatrix_mkPathTrialMatrix n d m a extraOne lastReduced)]
      let i0 : Fin n := ⟨d + pathP2Rows m a lastReduced + rv, by omega⟩
      let wcol : Fin m → Fin n := fun g ↦
        have hlt : g.1 * a + p3LocCol rv m a lastReduced g < pathP2Cols m a lastReduced :=
          grpCol_offset_lt ha g ⟨p3LocCol rv m a lastReduced g,
            p3LocCol_lt_grpCols rv m ha lastReduced g⟩
        ⟨d + (g.1 * a + p3LocCol rv m a lastReduced g), by omega⟩
      have hwcol_inj : Function.Injective wcol := by
        intro g₁ g₂ hg
        have hv := congrArg Fin.val hg; dsimp [wcol] at hv
        have heq : g₁.1 * a + p3LocCol rv m a lastReduced g₁ =
            g₂.1 * a + p3LocCol rv m a lastReduced g₂ := by omega
        have hd1 : (g₁.1 * a + p3LocCol rv m a lastReduced g₁) / a = g₁.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < a),
            Nat.div_eq_of_lt (p3LocCol_lt_a rv m ha lastReduced g₁), zero_add]
        have hd2 : (g₂.1 * a + p3LocCol rv m a lastReduced g₂) / a = g₂.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < a),
            Nat.div_eq_of_lt (p3LocCol_lt_a rv m ha lastReduced g₂), zero_add]
        exact Fin.ext (by rw [← hd1, heq, hd2])
      have hset_eq : Finset.univ.filter (fun j : Fin n ↦ A i0 j = 1) =
          (Finset.univ.filter (fun g : Fin m ↦ trial1Block m r g = 1)).image wcol := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj1
          dsimp [A, mkPathTrialMatrix, i0] at hj1
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hj1
          by_cases hbound : j.1 < d ∨ d + pathP2Cols m a lastReduced ≤ j.1 ∨
              d + pathP2Rows m a lastReduced + m ≤ d + pathP2Rows m a lastReduced + rv
          · rw [ite_eq_left hbound] at hj1; exact absurd hj1 (by decide)
          · rw [ite_eq_right hbound] at hj1
            have hv_lt : j.1 - d < pathP2Cols m a lastReduced := by omega
            let g : Fin m := ⟨(j.1 - d) / a, div_lt_of_lt_pathP2Cols hv_lt⟩
            have hg_val : g.1 = (j.1 - d) / a := rfl
            have hlc_lt : (j.1 - d) % a < grpCols m a lastReduced g :=
              mod_lt_grpCols_of_lt_pathP2Cols ha hv_lt
            have hr_sub : d + pathP2Rows m a lastReduced + rv -
                (d + pathP2Rows m a lastReduced) = rv := by omega
            have hcond : ((j.1 - d) % a = 0 ∧ rv = trial1Off1 m g.1) ∨
                ((j.1 - d) % a = 1 ∧ rv = g.1) ∨
                ((j.1 - d) % a + 1 = grpCols m a lastReduced g ∧ rv = trial1Off2 m g.1) := by
              by_contra hnot
              have hnot' : ¬ (((j.1 - d) % a = 0 ∧ d + pathP2Rows m a lastReduced + rv -
                    (d + pathP2Rows m a lastReduced) = trial1Off1 m ((j.1 - d) / a)) ∨
                  ((j.1 - d) % a = 1 ∧ d + pathP2Rows m a lastReduced + rv -
                    (d + pathP2Rows m a lastReduced) = (j.1 - d) / a) ∨
                  ((j.1 - d) % a + 1 =
                      (if lastReduced = true ∧ (j.1 - d) / a + 1 = m then a - 1 else a) ∧
                    d + pathP2Rows m a lastReduced + rv -
                      (d + pathP2Rows m a lastReduced) = trial1Off2 m ((j.1 - d) / a))) := by
                rw [hr_sub]; exact hnot
              rw [ite_eq_right hnot'] at hj1
              exact absurd hj1 (by decide)
            obtain ⟨hd1, hd2, hd3⟩ := trial1Off_distinct hm g
            have hdiv_eq := Nat.div_add_mod (j.1 - d) a
            rw [Nat.mul_comm] at hdiv_eq
            refine ⟨g, (trial1Block_eq_one_iff_off hm r g).mpr ?_, Fin.ext ?_⟩
            · rcases hcond with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            · change d + (g.1 * a + p3LocCol rv m a lastReduced g) = j.1
              unfold p3LocCol
              rcases hcond with ⟨hlc, h⟩ | ⟨hlc, h⟩ | ⟨hlc, h⟩
              · rw [ite_eq_left h, hg_val]; omega
              · rw [ite_eq_right (by omega), ite_eq_left h, hg_val]; omega
              · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                have hlc_eq : grpCols m a lastReduced g - 1 = (j.1 - d) % a := by omega
                rw [hlc_eq, hg_val]; omega
        · rintro ⟨g, hg1, rfl⟩
          have hr_iff := (trial1Block_eq_one_iff_off hm r g).mp hg1
          dsimp [r] at hr_iff
          obtain ⟨hd1, hd2, hd3⟩ := trial1Off_distinct hm g
          let lc := p3LocCol rv m a lastReduced g
          have hlc_a : lc < a := p3LocCol_lt_a rv m ha lastReduced g
          have hv_lt : g.1 * a + lc < pathP2Cols m a lastReduced :=
            grpCol_offset_lt ha g ⟨lc, p3LocCol_lt_grpCols rv m ha lastReduced g⟩
          dsimp [A, mkPathTrialMatrix, i0, wcol]
          change (if _ then _ else _) = 1
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by dsimp [lc] at hv_lt ⊢; omega)]
          have hsub_v : d + (g.1 * a + lc) - d = g.1 * a + lc := by omega
          have hsub_r : d + pathP2Rows m a lastReduced + rv -
              (d + pathP2Rows m a lastReduced) = rv := by omega
          have hdiv : (g.1 * a + lc) / a = g.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < a),
              Nat.div_eq_of_lt hlc_a, zero_add]
          have hmod : (g.1 * a + lc) % a = lc := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlc_a]
          change (if (((d + (g.1 * a + lc) - d) % a = 0 ∧ _) ∨ _ ∨ _) then 1 else 0) = 1
          rw [hsub_v, hsub_r, hdiv, hmod, ite_eq_left_iff]
          intro hnot; exfalso; apply hnot
          rcases hr_iff with h1 | h2 | h3
          · exact Or.inl ⟨by simp [lc, p3LocCol, h1], h1⟩
          · exact Or.inr (Or.inl ⟨by
              dsimp [lc, p3LocCol]; rw [ite_eq_right (by omega), ite_eq_left h2], h2⟩)
          · refine Or.inr (Or.inr ⟨?_, h3⟩)
            dsimp [lc, p3LocCol]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            unfold grpCols; split_ifs <;> omega
      change #(Finset.univ.filter (fun j : Fin n ↦ A i0 j = 1)) = 3
      rw [hset_eq, Finset.card_image_of_injective _ hwcol_inj,
        ← rowSum_eq_card_filter (isZeroOneMatrix_trial1Block m) r, rowSum_trial1Block hm r]
    · simp [mul_comm]
  rw [hs1, hs2, hs3]

private lemma hasNoZeroMinor_mkPathTrialMatrix {k d m a : ℕ} {extraOne lastReduced : Bool}
    (hk : 1 ≤ k) (ha : 3 ≤ a) (hm : 4 ≤ m) (hlast : lastReduced = true → a = 3)
    (hn_col : d + pathP2Cols m a lastReduced = 2 * k + 1) (hd_bound : d + 2 * a ≤ k + 3) :
    HasNoZeroMinor k (mkPathTrialMatrix (2 * k + 1) d m a extraOne lastReduced) := by
  have hcP2_eq : pathP2Cols m a lastReduced = pathP2Rows m a lastReduced + m :=
    pathP2Cols_eq_add (by omega) ha lastReduced
  have hn_row : d + pathP2Rows m a lastReduced + m = 2 * k + 1 := by omega
  let A := mkPathTrialMatrix (2 * k + 1) d m a extraOne lastReduced
  rw [hasNoZeroMinor_iff_card_nonnull_cols hk (by omega)]
  intro R hR
  let N := Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ ∃ i ∈ R, A i j ≠ 0)
  change 2 * k + 1 - k + 1 ≤ #N
  let p2Row : (g : Fin m) → Fin (grpRows m a lastReduced g) → Fin (2 * k + 1) :=
    fun g u ↦ ⟨d + (g.1 * (a - 1) + u.1), by have := grpRow_offset_lt ha g u; omega⟩
  let p3Row : Fin m → Fin (2 * k + 1) :=
    fun r ↦ ⟨d + pathP2Rows m a lastReduced + r.1, by have := r.2; omega⟩
  let p2Col : (g : Fin m) → Fin (grpCols m a lastReduced g) → Fin (2 * k + 1) :=
    fun g v ↦ ⟨d + (g.1 * a + v.1), by have := grpCol_offset_lt ha g v; omega⟩
  let Rtop := R.filter (fun i : Fin (2 * k + 1) ↦ i.1 < d)
  let Sgrp : (g : Fin m) → Finset (Fin (grpRows m a lastReduced g)) :=
    fun g ↦ Finset.univ.filter (fun u ↦ p2Row g u ∈ R)
  let T : Finset (Fin m) := Finset.univ.filter (fun r ↦ p3Row r ∈ R)
  have hRtop_le : #Rtop ≤ d := by
    have hsub : Rtop.image Fin.val ⊆ Finset.range d := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    exact (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
      ((Finset.card_le_card hsub).trans (Finset.card_range d).le)
  have hp2Row_div : ∀ g u, ((p2Row g u).1 - d) / (a - 1) = g.1 ∧
      ((p2Row g u).1 - d) % (a - 1) = u.1 := fun g u ↦ by
    have hlt : u.1 < a - 1 := by
      have := u.2; unfold grpRows grpCols at this; split_ifs at this <;> omega
    have hsub : (p2Row g u).1 - d = u.1 + g.1 * (a - 1) := by dsimp [p2Row]; omega
    rw [hsub]
    exact ⟨by rw [Nat.add_mul_div_right _ _ (by omega : 0 < a - 1), Nat.div_eq_of_lt hlt,
        zero_add],
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]⟩
  have hp2Col_div : ∀ g v, ((p2Col g v).1 - d) / a = g.1 ∧
      ((p2Col g v).1 - d) % a = v.1 := fun g v ↦ by
    have hlt : v.1 < a := by have := v.2; unfold grpCols at this; split_ifs at this <;> omega
    have hsub : (p2Col g v).1 - d = v.1 + g.1 * a := by dsimp [p2Col]; omega
    rw [hsub]
    exact ⟨by rw [Nat.add_mul_div_right _ _ (by omega : 0 < a), Nat.div_eq_of_lt hlt, zero_add],
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]⟩
  have hpart : #Rtop + (∑ g : Fin m, #(Sgrp g)) + #T = k := by
    let Rmid := R.filter (fun i : Fin (2 * k + 1) ↦
      d ≤ i.1 ∧ i.1 < d + pathP2Rows m a lastReduced)
    let Rbot := R.filter (fun i : Fin (2 * k + 1) ↦ d + pathP2Rows m a lastReduced ≤ i.1)
    have h1 := Finset.card_filter_add_card_filter_not
      (fun i : Fin (2 * k + 1) ↦ i.1 < d) (s := R)
    have h2 := Finset.card_filter_add_card_filter_not
      (fun i : Fin (2 * k + 1) ↦ i.1 < d + pathP2Rows m a lastReduced)
      (s := R.filter (fun i : Fin (2 * k + 1) ↦ ¬ i.1 < d))
    have heq_mid : (R.filter (fun i : Fin (2 * k + 1) ↦ ¬ i.1 < d)).filter
        (fun i ↦ i.1 < d + pathP2Rows m a lastReduced) = Rmid := by
      ext i; simp only [Rmid, Finset.mem_filter, not_lt, and_assoc]
    have heq_bot : (R.filter (fun i : Fin (2 * k + 1) ↦ ¬ i.1 < d)).filter
        (fun i ↦ ¬ i.1 < d + pathP2Rows m a lastReduced) = Rbot := by
      ext i; simp only [Rbot, Finset.mem_filter, not_lt]
      exact ⟨fun ⟨⟨hiR, _⟩, hge⟩ ↦ ⟨hiR, hge⟩, fun ⟨hiR, hge⟩ ↦ ⟨⟨hiR, by omega⟩, hge⟩⟩
    rw [heq_mid, heq_bot] at h2
    have hmid_eq : Rmid = Finset.univ.biUnion (fun g : Fin m ↦ (Sgrp g).image (p2Row g)) := by
      ext i; simp only [Rmid, Sgrp, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨hiR, hge, hlt⟩
        have hu_lt : i.1 - d < pathP2Rows m a lastReduced := by omega
        let g : Fin m := ⟨(i.1 - d) / (a - 1), div_lt_of_lt_pathP2Rows hu_lt⟩
        let u : Fin (grpRows m a lastReduced g) :=
          ⟨(i.1 - d) % (a - 1), mod_lt_grpRows_of_lt_pathP2Rows ha hu_lt⟩
        have hiu : p2Row g u = i := Fin.ext (by
          dsimp [p2Row, g, u]
          have hdiv := Nat.div_add_mod (i.1 - d) (a - 1)
          rw [Nat.mul_comm] at hdiv; omega)
        exact ⟨g, u, hiu.symm ▸ hiR, hiu⟩
      · rintro ⟨g, u, huR, rfl⟩
        exact ⟨huR, by dsimp [p2Row]; omega,
          by dsimp [p2Row]; have := grpRow_offset_lt ha g u; omega⟩
    have hmid_card : #Rmid = ∑ g : Fin m, #(Sgrp g) := by
      rw [hmid_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g _ ↦ Finset.card_image_of_injective _ fun u₁ u₂ h ↦ ?_
        exact Fin.ext (by rw [← (hp2Row_div g u₁).2, h, (hp2Row_div g u₂).2])
      · intro g₁ _ g₂ _ hne
        refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hne ?_
        rw [Finset.mem_image] at hi1 hi2
        obtain ⟨u₁, _, rfl⟩ := hi1; obtain ⟨u₂, _, heq⟩ := hi2
        exact Fin.ext (by rw [← (hp2Row_div g₁ u₁).1, ← heq, (hp2Row_div g₂ u₂).1])
    have hbot_eq : Rbot = T.image p3Row := by
      ext i; simp only [Rbot, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hiR, hge⟩
        let r : Fin m := ⟨i.1 - (d + pathP2Rows m a lastReduced), by have := i.2; omega⟩
        have hir : p3Row r = i := Fin.ext (by dsimp [p3Row, r]; omega)
        exact ⟨r, hir.symm ▸ hiR, hir⟩
      · rintro ⟨r, hrR, rfl⟩
        exact ⟨hrR, by dsimp [p3Row]; omega⟩
    have hbot_card : #Rbot = #T := by
      rw [hbot_eq]
      exact Finset.card_image_of_injective _ fun r₁ r₂ h ↦
        Fin.ext (by have hv := congrArg Fin.val h; dsimp [p3Row] at hv; omega)
    rw [hmid_card, hbot_card] at h2
    change #Rtop + _ = #R at h1; omega
  have hA_p2 : ∀ g u v, A (p2Row g u) (p2Col g v) = pathBlock (grpCols m a lastReduced g) u v := by
    intro g u v
    dsimp [A, mkPathTrialMatrix, p2Row, p2Col]
    have hu_lt := grpRow_offset_lt ha g u
    have hv_lt := grpCol_offset_lt ha g v
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    change (if ((p2Row g u).1 - d) / (a - 1) = ((p2Col g v).1 - d) / a ∧
      (((p2Col g v).1 - d) % a = ((p2Row g u).1 - d) % (a - 1) ∨
        ((p2Col g v).1 - d) % a = ((p2Row g u).1 - d) % (a - 1) + 1) then 1 else 0) = _
    rw [(hp2Row_div g u).1, (hp2Row_div g u).2, (hp2Col_div g v).1, (hp2Col_div g v).2,
      pathBlock_apply]; simp
  have hA_p3 : ∀ r g v, A (p3Row r) (p2Col g v) =
      if (v.1 = 0 ∧ r.1 = trial1Off1 m g.1) ∨ (v.1 = 1 ∧ r.1 = g.1) ∨
          (v.1 + 1 = grpCols m a lastReduced g ∧ r.1 = trial1Off2 m g.1) then 1 else 0 := by
    intro r g v
    have hv_lt := grpCol_offset_lt ha g v
    dsimp [A, mkPathTrialMatrix, p3Row, p2Col]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by have := r.2; omega)]
    have hsub_r : d + pathP2Rows m a lastReduced + r.1 -
        (d + pathP2Rows m a lastReduced) = r.1 := by omega
    change (if (((p2Col g v).1 - d) % a = 0 ∧ d + pathP2Rows m a lastReduced + r.1 -
        (d + pathP2Rows m a lastReduced) = _) ∨ _ ∨ _
      then 1 else 0) = _
    rw [(hp2Col_div g v).1, (hp2Col_div g v).2, hsub_r]; rfl
  let BT : (g : Fin m) → Finset (Fin (grpCols m a lastReduced g)) :=
    fun g ↦ Finset.univ.filter (fun v ↦ ∃ r ∈ T, A (p3Row r) (p2Col g v) ≠ 0)
  let NP : (g : Fin m) → Finset (Fin (grpCols m a lastReduced g)) :=
    fun g ↦ Finset.univ.filter (fun v ↦ ∃ u ∈ Sgrp g, pathBlock (grpCols m a lastReduced g) u v ≠ 0)
  let Cgrp : (g : Fin m) → Finset (Fin (grpCols m a lastReduced g)) := fun g ↦ BT g ∪ NP g
  have hcov_total : #Rtop + (∑ g : Fin m, #(Cgrp g)) ≤ #N := by
    let Nleft := Rtop
    let Nright := Finset.univ.biUnion (fun g : Fin m ↦ (Cgrp g).image (p2Col g))
    have hleft_sub : Nleft ⊆ N := fun j hj ↦ by
      obtain ⟨hjR, hjlt⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, j, hjR, ?_⟩
      dsimp [A, mkPathTrialMatrix]; rw [ite_eq_left hjlt]; simp
    have hright_sub : Nright ⊆ N := by
      intro j hj; rw [Finset.mem_biUnion] at hj; obtain ⟨g, _, hjg⟩ := hj
      rw [Finset.mem_image] at hjg; obtain ⟨v, hv, rfl⟩ := hjg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hv with hvB | hvP
      · obtain ⟨_, r, hrT, hne⟩ := Finset.mem_filter.mp hvB
        exact ⟨p3Row r, (Finset.mem_filter.mp hrT).2, hne⟩
      · obtain ⟨_, u, huS, hne⟩ := Finset.mem_filter.mp hvP
        exact ⟨p2Row g u, (Finset.mem_filter.mp huS).2, by rw [hA_p2]; exact hne⟩
    have hdisj : Disjoint Nleft Nright := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      have hjlt := (Finset.mem_filter.mp hj1).2
      rw [Finset.mem_biUnion] at hj2; obtain ⟨g, _, hjg⟩ := hj2
      rw [Finset.mem_image] at hjg; obtain ⟨v, _, rfl⟩ := hjg
      dsimp [p2Col] at hjlt; omega
    have hright_card : #Nright = ∑ g : Fin m, #(Cgrp g) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g _ ↦ Finset.card_image_of_injective _ fun v₁ v₂ h ↦ ?_
        exact Fin.ext (by rw [← (hp2Col_div g v₁).2, h, (hp2Col_div g v₂).2])
      · intro g₁ _ g₂ _ hne
        refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ hne ?_
        rw [Finset.mem_image] at hj1 hj2
        obtain ⟨v₁, _, rfl⟩ := hj1; obtain ⟨v₂, _, heq⟩ := hj2
        exact Fin.ext (by rw [← (hp2Col_div g₁ v₁).1, ← heq, (hp2Col_div g₂ v₂).1])
    calc #Rtop + (∑ g : Fin m, #(Cgrp g)) = #(Nleft ∪ Nright) := by
          rw [Finset.card_union_of_disjoint hdisj, hright_card]
      _ ≤ #N := Finset.card_le_card (Finset.union_subset hleft_sub hright_sub)
  have hw_ge2 : ∀ g : Fin m, 2 ≤ grpCols m a lastReduced g := fun g ↦ by
    unfold grpCols; split_ifs <;> omega
  have hC_ge0 : ∀ g : Fin m, #(Sgrp g) ≤ #(Cgrp g) := fun g ↦ by
    by_cases h0 : #(Sgrp g) = 0
    · omega
    · have h1 := card_nonnull_cols_pathBlock (S := Sgrp g) (by omega)
      exact (by omega : #(Sgrp g) ≤ #(Sgrp g) + 1).trans
        (h1.trans (Finset.card_le_card Finset.subset_union_right))
  have hBT_off1 : ∀ g : Fin m, (⟨trial1Off1 m g.1, trial1Off1_lt hm g⟩ : Fin m) ∈ T →
      (⟨0, by have := hw_ge2 g; omega⟩ : Fin (grpCols m a lastReduced g)) ∈ BT g :=
    fun g hmem ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hmem, by rw [hA_p3]; simp⟩
  have hBT_diag : ∀ g : Fin m, g ∈ T →
      (⟨1, by have := hw_ge2 g; omega⟩ : Fin (grpCols m a lastReduced g)) ∈ BT g :=
    fun g hmem ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hmem, by rw [hA_p3]; simp⟩
  have hBT_off2 : ∀ g : Fin m, (⟨trial1Off2 m g.1, trial1Off2_lt hm g⟩ : Fin m) ∈ T →
      (⟨grpCols m a lastReduced g - 1, by have := hw_ge2 g; omega⟩ :
        Fin (grpCols m a lastReduced g)) ∈ BT g := fun g hmem ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hmem, by
      rw [hA_p3]; have := hw_ge2 g
      have hlast_col : grpCols m a lastReduced g - 1 + 1 = grpCols m a lastReduced g := by omega
      simp [hlast_col]⟩
  have hC_ge1 : ∀ g : Fin m,
      (1 ≤ #(Sgrp g) ∨ ∃ r ∈ T, trial1Block m r g ≠ 0) → #(Sgrp g) + 1 ≤ #(Cgrp g) := by
    intro g hcond
    by_cases hSpos : 1 ≤ #(Sgrp g)
    · exact (card_nonnull_cols_pathBlock hSpos).trans
        (Finset.card_le_card Finset.subset_union_right)
    · have hS0 : #(Sgrp g) = 0 := by omega
      rcases hcond with h | ⟨r, hrT, hne⟩
      · omega
      · have hr1 := ((isZeroOneMatrix_trial1Block m).ne_zero_iff_eq_one r g).mp hne
        have hBT_pos : ∀ {v}, v ∈ BT g → #(Sgrp g) + 1 ≤ #(Cgrp g) := fun hv ↦ by
          have : 0 < #(Cgrp g) := Finset.card_pos.mpr ⟨_, Finset.mem_union_left (NP g) hv⟩
          omega
        rcases (trial1Block_eq_one_iff_off hm r g).mp hr1 with h1 | h2 | h3
        · exact hBT_pos (hBT_off1 g
            ((Fin.ext h1.symm : (⟨trial1Off1 m g.1, trial1Off1_lt hm g⟩ : Fin m) = r) ▸ hrT))
        · exact hBT_pos (hBT_diag g ((Fin.ext h2.symm : g = r) ▸ hrT))
        · exact hBT_pos (hBT_off2 g
            ((Fin.ext h3.symm : (⟨trial1Off2 m g.1, trial1Off2_lt hm g⟩ : Fin m) = r) ▸ hrT))
  have hC_end : ∀ g : Fin m,
      (⟨trial1Off1 m g.1, trial1Off1_lt hm g⟩ : Fin m) ∈ T →
      (⟨trial1Off2 m g.1, trial1Off2_lt hm g⟩ : Fin m) ∈ T →
      #(Sgrp g) < grpRows m a lastReduced g → #(Sgrp g) + 2 ≤ #(Cgrp g) := by
    intro g ho1 ho2 hSlt
    have hend : ({⟨0, by have := hw_ge2 g; omega⟩,
        ⟨grpCols m a lastReduced g - 1, by have := hw_ge2 g; omega⟩} :
          Finset (Fin (grpCols m a lastReduced g))) ⊆ BT g := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hBT_off1 g ho1
      · exact hBT_off2 g ho2
    have hle : #(Sgrp g) ≤ grpCols m a lastReduced g - 2 := by
      have hlt : #(Sgrp g) < grpCols m a lastReduced g - 1 := hSlt
      omega
    exact (card_endCols_union_nonnull_cols_pathBlock (hw_ge2 g) hle).trans
      (Finset.card_le_card (Finset.union_subset_union_left hend))
  by_cases hT0 : #T = 0
  · have hs2_gt : a - 1 < ∑ g : Fin m, #(Sgrp g) := by omega
    let Gne := Finset.univ.filter (fun g : Fin m ↦ 1 ≤ #(Sgrp g))
    have hGne_ge2 : 2 ≤ #Gne := by
      by_contra! hlt2
      have hsum_le : (∑ g : Fin m, #(Sgrp g)) ≤ a - 1 := by
        have hzero : ∀ g : Fin m, g ∉ Gne → #(Sgrp g) = 0 := fun g hg ↦ by
          simp only [Gne, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hg; omega
        rw [← Finset.sum_subset (Finset.subset_univ Gne) (fun g _ hg ↦ hzero g hg)]
        have hle_each : ∀ g ∈ Gne, #(Sgrp g) ≤ a - 1 := fun g _ ↦ by
          have h1 : #(Sgrp g) ≤ grpRows m a lastReduced g := by
            simpa using Finset.card_le_univ (Sgrp g)
          have h2 : grpRows m a lastReduced g ≤ a - 1 := by
            unfold grpRows grpCols; split_ifs <;> omega
          exact h1.trans h2
        calc (∑ g ∈ Gne, #(Sgrp g)) ≤ ∑ _g ∈ Gne, (a - 1) := Finset.sum_le_sum hle_each
          _ = #Gne * (a - 1) := by simp
          _ ≤ 1 * (a - 1) := Nat.mul_le_mul_right (a - 1) (by omega)
          _ = a - 1 := Nat.one_mul _
      omega
    have hsum_cov : (∑ g : Fin m, #(Sgrp g)) + #Gne ≤ ∑ g : Fin m, #(Cgrp g) := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      by_cases hg : 1 ≤ #(Sgrp g)
      · rw [ite_eq_left hg]; exact hC_ge1 g (Or.inl hg)
      · rw [ite_eq_right hg, add_zero]; exact hC_ge0 g
    omega
  · by_cases hTle : #T ≤ m - 2
    · let GT := Finset.univ.filter (fun g : Fin m ↦ ∃ r ∈ T, trial1Block m r g ≠ 0)
      have hGT : #T + 2 ≤ #GT := card_nonnull_cols_trial1Block hm (by omega) hTle
      have hsum_cov : (∑ g : Fin m, #(Sgrp g)) + #GT ≤ ∑ g : Fin m, #(Cgrp g) := by
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun g _ ↦ ?_
        by_cases hg : ∃ r ∈ T, trial1Block m r g ≠ 0
        · rw [ite_eq_left hg]; exact hC_ge1 g (Or.inr hg)
        · rw [ite_eq_right hg, add_zero]; exact hC_ge0 g
      omega
    · by_cases hTm1 : #T = m - 1
      · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp
          (show #(Tᶜ) = 1 by rw [Finset.card_compl, Fintype.card_fin]; omega)
        have hmemT : ∀ r : Fin m, r ∈ T ↔ r ≠ r₀ := fun r ↦ by
          rw [← Finset.notMem_compl, hr₀, Finset.mem_singleton]
        have hall_ge1 : ∀ g : Fin m, #(Sgrp g) + 1 ≤ #(Cgrp g) := fun g ↦ by
          have h2 := two_le_card_rows_trial1Block_of_card_ge hm (by omega : m - 1 ≤ #T) g
          obtain ⟨r, hr⟩ := Finset.card_pos.mp
            (by omega : 0 < #(T.filter (fun i : Fin m ↦ trial1Block m i g = 1)))
          rw [Finset.mem_filter] at hr
          exact hC_ge1 g (Or.inr ⟨r, hr.1, by rw [hr.2]; decide⟩)
        by_cases hex2 : ∃ g : Fin m, #(Sgrp g) + 2 ≤ #(Cgrp g)
        · obtain ⟨g₀, hg₀⟩ := hex2
          have hsum_cov : (∑ g : Fin m, #(Sgrp g)) + m + 1 ≤ ∑ g : Fin m, #(Cgrp g) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀),
              ← Finset.add_sum_erase _ (fun g ↦ #(Cgrp g)) (Finset.mem_univ g₀)]
            have herase : (∑ g ∈ Finset.univ.erase g₀, (#(Sgrp g) + 1)) ≤
                ∑ g ∈ Finset.univ.erase g₀, #(Cgrp g) :=
              Finset.sum_le_sum fun g _ ↦ hall_ge1 g
            rw [Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_fin, smul_eq_mul,
              Nat.mul_one] at herase
            omega
          omega
        · exfalso
          push Not at hex2
          let B := Finset.univ.filter (fun g : Fin m ↦ g ≠ r₀ ∧ trial1Block m r₀ g = 1)
          have hB_eq :
              B = (Finset.univ.filter (fun g : Fin m ↦ trial1Block m r₀ g = 1)).erase r₀ := by
            ext g; simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          have hr₀_mem : r₀ ∈ Finset.univ.filter (fun g : Fin m ↦ trial1Block m r₀ g = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, trial1Block_diag hm r₀⟩
          have hB_card : #B = 2 := by
            rw [hB_eq, Finset.card_erase_of_mem hr₀_mem,
              ← rowSum_eq_card_filter (isZeroOneMatrix_trial1Block m) r₀,
              rowSum_trial1Block hm r₀]
          have hgrp_bound : ∀ g : Fin m,
              grpRows m a lastReduced g ≤ #(Sgrp g) + if g ∈ B then a - 2 else 0 := by
            intro g
            by_cases hgB : g ∈ B
            · rw [ite_eq_left hgB]
              obtain ⟨_, ⟨hg_ner₀, _⟩⟩ := Finset.mem_filter.mp hgB
              by_cases hw3 : 3 ≤ grpCols m a lastReduced g
              · have hSpos : 1 ≤ #(Sgrp g) := by
                  by_contra! hS0
                  have hgT : g ∈ T := (hmemT g).mpr hg_ner₀
                  obtain ⟨hd1, hd2, hd3⟩ := trial1Off_distinct hm g
                  have hor : (⟨trial1Off1 m g.1, trial1Off1_lt hm g⟩ : Fin m) ∈ T ∨
                      (⟨trial1Off2 m g.1, trial1Off2_lt hm g⟩ : Fin m) ∈ T := by
                    by_cases h1 : (⟨trial1Off1 m g.1, trial1Off1_lt hm g⟩ : Fin m) = r₀
                    · refine Or.inr ((hmemT _).mpr fun h2 ↦ hd3 ?_)
                      exact congrArg Fin.val (h1.trans h2.symm)
                    · exact Or.inl ((hmemT _).mpr h1)
                  have h2col : 2 ≤ #(BT g) := by
                    rcases hor with ho1 | ho2
                    · have hne : (⟨0, by omega⟩ : Fin (grpCols m a lastReduced g)) ≠
                          ⟨1, by omega⟩ := by simp [Fin.ext_iff]
                      exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun v hv ↦ by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                        rcases hv with rfl | rfl
                        · exact hBT_off1 g ho1
                        · exact hBT_diag g hgT)
                    · have hne : (⟨1, by omega⟩ : Fin (grpCols m a lastReduced g)) ≠
                          ⟨grpCols m a lastReduced g - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
                      exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun v hv ↦ by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                        rcases hv with rfl | rfl
                        · exact hBT_diag g hgT
                        · exact hBT_off2 g ho2)
                  have hle2 : 2 ≤ #(Cgrp g) :=
                    h2col.trans (Finset.card_le_card Finset.subset_union_left)
                  have := hex2 g; omega
                have hgr_le : grpRows m a lastReduced g ≤ a - 1 := by
                  unfold grpRows grpCols; split_ifs <;> omega
                omega
              · have hlr_true : lastReduced = true := by
                  by_contra hlr_f; simp [grpCols, hlr_f] at hw3; omega
                have ha3 : a = 3 := hlast hlr_true
                have hgr1 : grpRows m a lastReduced g ≤ 1 := by
                  unfold grpRows; omega
                omega
            · rw [ite_eq_right hgB, add_zero]
              have hnotB : g = r₀ ∨ trial1Block m r₀ g ≠ 1 := by
                by_cases hgr₀ : g = r₀
                · exact Or.inl hgr₀
                · exact Or.inr fun h1 ↦ hgB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr₀, h1⟩)
              obtain ⟨hd1, hd2, hd3⟩ := trial1Off_distinct hm g
              have ho1 : (⟨trial1Off1 m g.1, trial1Off1_lt hm g⟩ : Fin m) ∈ T := by
                refine (hmemT _).mpr fun heq ↦ ?_
                have hval : r₀.1 = trial1Off1 m g.1 := (congrArg Fin.val heq).symm
                rcases hnotB with rfl | hne1
                · exact hd1 hval.symm
                · exact hne1 ((trial1Block_eq_one_iff_off hm r₀ g).mpr (Or.inl hval))
              have ho2 : (⟨trial1Off2 m g.1, trial1Off2_lt hm g⟩ : Fin m) ∈ T := by
                refine (hmemT _).mpr fun heq ↦ ?_
                have hval : r₀.1 = trial1Off2 m g.1 := (congrArg Fin.val heq).symm
                rcases hnotB with rfl | hne1
                · exact hd2 hval.symm
                · exact hne1 ((trial1Block_eq_one_iff_off hm r₀ g).mpr (Or.inr (Or.inr hval)))
              by_contra! hlt
              have := hC_end g ho1 ho2 hlt
              have := hex2 g; omega
          have hsum_rows : pathP2Rows m a lastReduced ≤ (∑ g : Fin m, #(Sgrp g)) + 2 * (a - 2) := by
            calc pathP2Rows m a lastReduced = ∑ g : Fin m, grpRows m a lastReduced g :=
                  (sum_grpRows (by omega) ha lastReduced).symm
              _ ≤ ∑ g : Fin m, (#(Sgrp g) + if g ∈ B then a - 2 else 0) :=
                  Finset.sum_le_sum fun g _ ↦ hgrp_bound g
              _ = (∑ g : Fin m, #(Sgrp g)) + #B * (a - 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                    Finset.sum_const, smul_eq_mul]
              _ = (∑ g : Fin m, #(Sgrp g)) + 2 * (a - 2) := by rw [hB_card]
          omega
      · have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T
          (by have := Finset.card_le_univ T; simp at this ⊢; omega)
        have hTm : #T = m := by rw [hTuniv, Finset.card_fin]
        have hall_ge1 : ∀ g : Fin m, #(Sgrp g) + 1 ≤ #(Cgrp g) := fun g ↦
          hC_ge1 g (Or.inr ⟨g, hTuniv ▸ Finset.mem_univ g, by rw [trial1Block_diag hm g]; decide⟩)
        let G2 := Finset.univ.filter (fun g : Fin m ↦ #(Sgrp g) < grpRows m a lastReduced g)
        have hG2_ge2 : 2 ≤ #G2 := by
          by_contra! hlt2
          have hsum_rows : pathP2Rows m a lastReduced ≤ (∑ g : Fin m, #(Sgrp g)) + (a - 1) := by
            have hbound : ∀ g : Fin m,
                grpRows m a lastReduced g ≤ #(Sgrp g) + if g ∈ G2 then a - 1 else 0 := by
              intro g; by_cases hg : g ∈ G2
              · rw [ite_eq_left hg]
                have : grpRows m a lastReduced g ≤ a - 1 := by
                  unfold grpRows grpCols; split_ifs <;> omega
                omega
              · rw [ite_eq_right hg, add_zero]
                simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hg
                exact hg
            calc pathP2Rows m a lastReduced = ∑ g : Fin m, grpRows m a lastReduced g :=
                  (sum_grpRows (by omega) ha lastReduced).symm
              _ ≤ ∑ g : Fin m, (#(Sgrp g) + if g ∈ G2 then a - 1 else 0) :=
                  Finset.sum_le_sum fun g _ ↦ hbound g
              _ = (∑ g : Fin m, #(Sgrp g)) + #G2 * (a - 1) := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                    Finset.sum_const, smul_eq_mul]
              _ ≤ (∑ g : Fin m, #(Sgrp g)) + 1 * (a - 1) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right (a - 1) (by omega)) _
              _ = (∑ g : Fin m, #(Sgrp g)) + (a - 1) := by rw [Nat.one_mul]
          omega
        have hsum_cov : (∑ g : Fin m, #(Sgrp g)) + m + #G2 ≤ ∑ g : Fin m, #(Cgrp g) := by
          rw [Finset.card_filter]
          have h1 : (∑ g : Fin m, #(Sgrp g)) + m = ∑ g : Fin m, (#(Sgrp g) + 1) := by
            rw [Finset.sum_add_distrib]; simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun g _ ↦ ?_
          by_cases hg : #(Sgrp g) < grpRows m a lastReduced g
          · rw [ite_eq_left hg]
            exact hC_end g (hTuniv ▸ Finset.mem_univ _) (hTuniv ▸ Finset.mem_univ _) hg
          · rw [ite_eq_right hg, add_zero]; exact hall_ge1 g
        omega

end UnifiedAssembly

/-! ## Modulo-$3$ Construction, Bound, and Counterexamples to Trial 2 -/

section Mod3Trial

/-- The $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix establishing the modulo-$3$ upper bound on
$\alpha(k, 2k + 1)$: Trial 2 matrices for $k < 6$, and the three-block path/$3$-regular matrices
for $k \ge 6$ split by $k \bmod 3$. -/
def trial3Mod3Matrix (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ :=
  if k < 6 then
    if k % 2 = 1 then trial2OddMatrix k else trial2EvenMatrix k
  else if k % 3 = 0 then
    mkPathTrialMatrix (2 * k + 1) (k - 4) ((k + 6) / 3) 3 false true
  else if k % 3 = 1 then
    mkPathTrialMatrix (2 * k + 1) (k - 3) ((k + 5) / 3) 3 true true
  else
    mkPathTrialMatrix (2 * k + 1) (k - 3) ((k + 4) / 3) 3 true false

/-- `trial3Mod3Matrix k` is a $\{0, 1\}$-matrix for every $k$. -/
lemma isZeroOneMatrix_trial3Mod3Matrix (k : ℕ) : IsZeroOneMatrix (trial3Mod3Matrix k) := by
  unfold trial3Mod3Matrix; split_ifs
  · exact isZeroOneMatrix_trial2OddMatrix k
  · exact isZeroOneMatrix_trial2EvenMatrix k
  · exact isZeroOneMatrix_mkPathTrialMatrix _ _ _ _ _ _
  · exact isZeroOneMatrix_mkPathTrialMatrix _ _ _ _ _ _
  · exact isZeroOneMatrix_mkPathTrialMatrix _ _ _ _ _ _

/-- `trial3Mod3Matrix k` has no $k \times k$ zero minor for every $k \ge 1$. -/
lemma hasNoZeroMinor_trial3Mod3Matrix {k : ℕ} (hk : 1 ≤ k) :
    HasNoZeroMinor k (trial3Mod3Matrix k) := by
  unfold trial3Mod3Matrix; split_ifs with hk6 hodd hm0 hm1
  · exact hasNoZeroMinor_trial2OddMatrix hk (Nat.odd_iff.mpr hodd)
  · exact hasNoZeroMinor_trial2EvenMatrix hk (Nat.even_iff.mpr (by omega))
  · refine hasNoZeroMinor_mkPathTrialMatrix hk le_rfl (by omega) (fun _ ↦ rfl) ?_ (by omega)
    unfold pathP2Cols; simp; omega
  · refine hasNoZeroMinor_mkPathTrialMatrix hk le_rfl (by omega) (fun _ ↦ rfl) ?_ (by omega)
    unfold pathP2Cols; simp; omega
  · refine hasNoZeroMinor_mkPathTrialMatrix hk le_rfl (by omega) (fun h ↦ by cases h) ?_ (by omega)
    unfold pathP2Cols; simp; omega

/-- Upper bound on the number of `1`s in `trial3Mod3Matrix k` for $k \ge 1$. -/
lemma onesCount_trial3Mod3Matrix_le {k : ℕ} (hk : 1 ≤ k) :
    onesCount (trial3Mod3Matrix k) ≤
      if k % 3 = 0 then (10 * k + 24) / 3
      else if k % 3 = 1 then (10 * k + 23) / 3
      else (10 * k + 25) / 3 := by
  unfold trial3Mod3Matrix
  by_cases hk6 : k < 6
  · rw [ite_eq_left hk6]
    by_cases hodd : k % 2 = 1
    · rw [ite_eq_left hodd, onesCount_trial2OddMatrix hk (Nat.odd_iff.mpr hodd)]
      split_ifs <;> omega
    · rw [ite_eq_right hodd, onesCount_trial2EvenMatrix hk (Nat.even_iff.mpr (by omega))]
      split_ifs <;> omega
  · rw [ite_eq_right hk6]
    by_cases hm0 : k % 3 = 0
    · rw [ite_eq_left hm0, ite_eq_left hm0,
        onesCount_mkPathTrialMatrix le_rfl (by omega) (fun h ↦ by cases h)
          (by unfold pathP2Rows; simp; omega) (by unfold pathP2Cols; simp; omega)]
      unfold pathP2Rows; simp; omega
    · rw [ite_eq_right hm0, ite_eq_right hm0]
      by_cases hm1 : k % 3 = 1
      · rw [ite_eq_left hm1, ite_eq_left hm1,
          onesCount_mkPathTrialMatrix le_rfl (by omega) (fun _ ↦ by omega)
            (by unfold pathP2Rows; simp; omega) (by unfold pathP2Cols; simp; omega)]
        unfold pathP2Rows; simp; omega
      · rw [ite_eq_right hm1, ite_eq_right hm1,
          onesCount_mkPathTrialMatrix le_rfl (by omega) (fun _ ↦ by omega)
            (by unfold pathP2Rows; simp; omega) (by unfold pathP2Cols; simp; omega)]
        unfold pathP2Rows; simp; omega

/-- Modulo-$3$ upper bound on $\alpha(k, 2k + 1)$ for all $k \ge 1$:
$(10k + 24) / 3$ when $k \equiv 0 \pmod{3}$, $(10k + 23) / 3$ when $k \equiv 1 \pmod{3}$, and
$(10k + 25) / 3$ when $k \equiv 2 \pmod{3}$. -/
theorem alpha_odd_mid_le_trial3_mod3 {k : ℕ} (hk : 1 ≤ k) :
    alpha k (2 * k + 1) ≤
      if k % 3 = 0 then (10 * k + 24) / 3
      else if k % 3 = 1 then (10 * k + 23) / 3
      else (10 * k + 25) / 3 :=
  (alpha_le_onesCount (isZeroOneMatrix_trial3Mod3Matrix k)
    (hasNoZeroMinor_trial3Mod3Matrix hk)).trans (onesCount_trial3Mod3Matrix_le hk)

/-- Counterexample bound at $k = 19$: $\alpha(19, 39) \le 71 < 72 = (7 \cdot 19 + 11) / 2$. -/
theorem alpha_19_39_le : alpha 19 39 ≤ 71 := by
  simpa using alpha_odd_mid_le_trial3_mod3 (k := 19) (by omega)

/-- Counterexample bound at $k = 20$: $\alpha(20, 41) \le 75 < 76 = (7 \cdot 20 + 12) / 2$. -/
theorem alpha_20_41_le : alpha 20 41 ≤ 75 := by
  simpa using alpha_odd_mid_le_trial3_mod3 (k := 20) (by omega)

/-- Counterexample bound at $k = 21$: $\alpha(21, 43) \le 78 < 79 = (7 \cdot 21 + 11) / 2$. -/
theorem alpha_21_43_le : alpha 21 43 ≤ 78 := by
  simpa using alpha_odd_mid_le_trial3_mod3 (k := 21) (by omega)

end Mod3Trial

/-! ## General-$a$ Congruence Bound and Sharp Asymptotic Slope -/

section GeneralAsymptotics

/-- The $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix for the general-$a$ construction: for
$3 \le a$ and $3a \le k$, uses $m = (k + 3a) / a$ copies of `pathBlock a`, $I_d$ of size
$d = (2k + 1) - ma$, and $m$ bottom rows guided by `trial1Block m`; falls back to `trial1Matrix k`
for smaller $a$ or $k$. -/
def trialGenMatrix (a k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℕ :=
  if 3 ≤ a ∧ 3 * a ≤ k then
    let m := (k + 3 * a) / a
    mkPathTrialMatrix (2 * k + 1) (2 * k + 1 - m * a) m a false false
  else trial1Matrix k

/-- `trialGenMatrix a k` is a $\{0, 1\}$-matrix for all $a, k$. -/
lemma isZeroOneMatrix_trialGenMatrix (a k : ℕ) : IsZeroOneMatrix (trialGenMatrix a k) := by
  unfold trialGenMatrix; split_ifs
  · exact isZeroOneMatrix_mkPathTrialMatrix _ _ _ _ _ _
  · exact isZeroOneMatrix_trial1Matrix k

private lemma mul_div_general_trial {a k : ℕ} (ha : 3 ≤ a) (hk : 3 * a ≤ k) :
    ((k + 3 * a) / a) * a = k + 3 * a - k % a ∧ 6 ≤ (k + 3 * a) / a ∧ k % a < a := by
  have hmod_lt : k % a < a := Nat.mod_lt k (by omega)
  have hmod_add : (k + 3 * a) % a = k % a := Nat.add_mul_mod_self_right k 3 a
  have hdiv_eq := Nat.div_add_mod (k + 3 * a) a
  rw [Nat.mul_comm, hmod_add] at hdiv_eq
  have hm6 : 6 ≤ (k + 3 * a) / a := by
    have h6 : 6 * a ≤ k + 3 * a := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr h6
  exact ⟨by omega, hm6, hmod_lt⟩

/-- For $3 \le a$ and $3a \le k$, `trialGenMatrix a k` has no $k \times k$ zero minor. -/
lemma hasNoZeroMinor_trialGenMatrix {a k : ℕ} (ha : 3 ≤ a) (hk : 3 * a ≤ k) :
    HasNoZeroMinor k (trialGenMatrix a k) := by
  unfold trialGenMatrix; rw [ite_eq_left ⟨ha, hk⟩]
  obtain ⟨hma, hm6, hmod_lt⟩ := mul_div_general_trial ha hk
  refine hasNoZeroMinor_mkPathTrialMatrix (by omega) ha (by omega) (fun h ↦ by cases h) ?_ ?_
  · unfold pathP2Cols; simp; omega
  · omega

/-- Exact number of `1`s in `trialGenMatrix a k` for $3 \le a$ and $3a \le k$. -/
lemma onesCount_trialGenMatrix {a k : ℕ} (ha : 3 ≤ a) (hk : 3 * a ≤ k) :
    onesCount (trialGenMatrix a k) =
      ((3 * a + 1) * k + (a + (a + 1) * (3 * a - k % a))) / a := by
  unfold trialGenMatrix; rw [ite_eq_left ⟨ha, hk⟩]
  obtain ⟨hma, hm6, hmod_lt⟩ := mul_div_general_trial ha hk
  let m := (k + 3 * a) / a
  have hma' : m * a = k + 3 * a - k % a := hma
  have hp2r : (k + 3 * a) / a * (a - 1) + (k + 3 * a) / a = (k + 3 * a) / a * a := by
    rw [← Nat.mul_add_one, show a - 1 + 1 = a by omega]
  rw [onesCount_mkPathTrialMatrix ha (by omega) (fun h ↦ by cases h)
    (by unfold pathP2Rows; simp; omega) (by unfold pathP2Cols; simp; omega)]
  unfold pathP2Rows; simp only [Bool.false_eq_true, ↓reduceIte]
  let cnt := 2 * k + 1 - m * a + 2 * (m * (a - 1)) + 3 * m
  change cnt = ((3 * a + 1) * k + (a + (a + 1) * (3 * a - k % a))) / a
  have hcnt_simp : cnt = 2 * k + 1 + m * a + m := by
    dsimp [cnt, m]; omega
  have hmul_eq : cnt * a = (3 * a + 1) * k + (a + (a + 1) * (3 * a - k % a)) := by
    rw [hcnt_simp]
    have hr_le : k % a ≤ 3 * a := by omega
    zify [hr_le, show k % a ≤ k + 3 * a by omega] at hma' ⊢
    calc (2 * (k : ℤ) + 1 + (m : ℤ) * (a : ℤ) + (m : ℤ)) * (a : ℤ)
        = 2 * (k : ℤ) * (a : ℤ) + (a : ℤ) + ((m : ℤ) * (a : ℤ)) * ((a : ℤ) + 1) := by ring
      _ = (3 * (a : ℤ) + 1) * (k : ℤ) +
          ((a : ℤ) + ((a : ℤ) + 1) * (3 * (a : ℤ) - (k : ℤ) % (a : ℤ))) := by
        rw [hma']; ring
  rw [← hmul_eq, Nat.mul_div_cancel _ (by omega : 0 < a)]

/-- Explicit congruence-class constant $C_a(r)$ in the upper bound
$\alpha(k, 2k + 1) \le ((3a + 1)k + C_a(k \bmod a)) / a$: recovers the Trial 1, Trial 2, and
Trial 3 constants at $a = 1, 2, 3$ and uses $4a^2 + 5a - (a + 1)r$ for $a \ge 4$. -/
def trialGenConst (a : ℕ) (r : Fin a) : ℕ :=
  if a = 1 then 5
  else if a = 2 then 12 - r.1
  else if a = 3 then
    if r.1 = 0 then 24 else if r.1 = 1 then 23 else 25
  else 4 * a ^ 2 + 5 * a - (a + 1) * r.1

/-- Definitional unfolding of `trialGenConst`. -/
lemma trialGenConst_def (a : ℕ) (r : Fin a) :
    trialGenConst a r =
      if a = 1 then 5
      else if a = 2 then 12 - r.1
      else if a = 3 then
        if r.1 = 0 then 24 else if r.1 = 1 then 23 else 25
      else 4 * a ^ 2 + 5 * a - (a + 1) * r.1 := by rfl

/-- Explicit general-$a$ upper bound on $\alpha(k, 2k + 1)$ for all $a \ge 1$ and $k \ge 1$ using
`trialGenConst`. -/
theorem alpha_odd_mid_le_trialGenConst {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    alpha k (2 * k + 1) ≤
      ((3 * a + 1) * k + trialGenConst a ⟨k % a, Nat.mod_lt k ha⟩) / a := by
  by_cases ha1 : a = 1
  · subst ha1
    simpa [trialGenConst] using alpha_odd_mid_le_four_mul_add_five hk
  · by_cases ha2 : a = 2
    · subst ha2
      have h2 := alpha_odd_mid_le_trial2 hk
      unfold trialGenConst
      by_cases hodd : Odd k
      · rw [ite_eq_left hodd] at h2
        have hm1 : k % 2 = 1 := Nat.odd_iff.mp hodd
        simpa [hm1] using h2
      · rw [ite_eq_right hodd] at h2
        have hm0 : k % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
        simpa [hm0] using h2
    · by_cases ha3 : a = 3
      · subst ha3
        have h3 := alpha_odd_mid_le_trial3_mod3 hk
        unfold trialGenConst
        simp only [show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide, ↓reduceIte]
        split_ifs at h3 ⊢ <;> exact h3
      · have ha4 : 4 ≤ a := by omega
        unfold trialGenConst
        rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right ha3]
        dsimp only
        by_cases hka : 3 * a ≤ k
        · have hcnt := (alpha_le_onesCount (isZeroOneMatrix_trialGenMatrix a k)
            (hasNoZeroMinor_trialGenMatrix (by omega) hka)).trans
            (onesCount_trialGenMatrix (by omega) hka).le
          refine hcnt.trans (Nat.div_le_div_right (Nat.add_le_add_left ?_ _))
          have hr_lt : k % a < a := Nat.mod_lt k ha
          have h1 : (a + 1) * (k % a) ≤ (a + 1) * a := Nat.mul_le_mul_left _ hr_lt.le
          have h2 : a + (a + 1) * (3 * a - k % a) + (a + 1) * (k % a) = 3 * a ^ 2 + 4 * a := by
            rw [add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            ring
          have h3 : 3 * a ^ 2 + 4 * a ≤ 4 * a ^ 2 + 5 * a := by nlinarith
          omega
        · refine (alpha_odd_mid_le_four_mul_add_five hk).trans
            ((Nat.le_div_iff_mul_le ha).mpr ?_)
          have hr_lt : k % a < a := Nat.mod_lt k ha
          have h1 : (a + 1) * (k % a) ≤ a ^ 2 := by nlinarith
          have h2 : a ^ 2 ≤ 4 * a ^ 2 + 5 * a := by nlinarith
          have h3 : (4 * k + 5) * a ≤ (3 * a + 1) * k + (3 * a ^ 2 + 5 * a) := by nlinarith
          omega

/-- General-$a$ upper bound on $\alpha(k, 2k + 1)$ in $\mathbb{N}$: for every positive integer $a$,
there exists $C : \mathrm{Fin}\, a \to \mathbb{N}$ depending only on $k \bmod a$ such that
$\alpha(k, 2k + 1) \le ((3a + 1)k + C(k \bmod a)) / a$ for all $k \ge 1$. -/
theorem alpha_odd_mid_le_general_trial {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : Fin a → ℕ, ∀ {k : ℕ}, 1 ≤ k →
      alpha k (2 * k + 1) ≤ ((3 * a + 1) * k + C ⟨k % a, Nat.mod_lt k ha⟩) / a :=
  ⟨trialGenConst a, fun hk ↦ alpha_odd_mid_le_trialGenConst ha hk⟩

/-- Real-division form of `alpha_odd_mid_le_trialGenConst` for $a \ge 1$ and $k \ge 1$. -/
theorem alpha_odd_mid_cast_le_trialGenConst {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    (alpha k (2 * k + 1) : ℝ) ≤
      ((3 * (a : ℝ) + 1) * (k : ℝ) + (trialGenConst a ⟨k % a, Nat.mod_lt k ha⟩ : ℝ)) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  rw [le_div_iff₀ ha_pos]
  have hmul : alpha k (2 * k + 1) * a ≤
      (3 * a + 1) * k + trialGenConst a ⟨k % a, Nat.mod_lt k ha⟩ :=
    (Nat.mul_le_mul_right a (alpha_odd_mid_le_trialGenConst ha hk)).trans (Nat.div_mul_le_self _ a)
  exact_mod_cast hmul

/-- Real-division form of the general-$a$ congruence upper bound on $\alpha(k, 2k + 1)$. -/
theorem alpha_odd_mid_cast_le_general_trial {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : Fin a → ℕ, ∀ {k : ℕ}, 1 ≤ k →
      (alpha k (2 * k + 1) : ℝ) ≤
        ((3 * (a : ℝ) + 1) * (k : ℝ) + (C ⟨k % a, Nat.mod_lt k ha⟩ : ℝ)) / (a : ℝ) :=
  ⟨trialGenConst a, fun hk ↦ alpha_odd_mid_cast_le_trialGenConst ha hk⟩

/-- Monotonicity of $\alpha(k, n)$ in the matrix order $n$ for $1 \le k \le n$. -/
theorem alpha_le_alpha_succ {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    alpha k n ≤ alpha k (n + 1) := by
  obtain ⟨A, h01, hA, hcnt⟩ :=
    exists_isZeroOneMatrix_onesCount_eq_alpha hk (by omega : k ≤ n + 1)
  rw [← hcnt]
  let B : Matrix (Fin n) (Fin n) ℕ := A.submatrix Fin.castSucc Fin.castSucc
  have hB01 : IsZeroOneMatrix B := h01.submatrix Fin.castSucc Fin.castSucc
  have hBminor : HasNoZeroMinor k B := by
    intro R C hR hC
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    obtain ⟨i', hi', j', hj', hij⟩ :=
      hA (R.map emb) (C.map emb) (by rw [Finset.card_map, hR]) (by rw [Finset.card_map, hC])
    rw [Finset.mem_map] at hi' hj'
    obtain ⟨i, hi, rfl⟩ := hi'
    obtain ⟨j, hj, rfl⟩ := hj'
    exact ⟨i, hi, j, hj, hij⟩
  have hBones : onesCount B ≤ onesCount A := by
    rw [onesCount_def, onesCount_def]
    let f : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) :=
      fun p ↦ (Fin.castSucc p.1, Fin.castSucc p.2)
    have hfinj : Function.Injective f := fun p₁ p₂ h ↦
      Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
        (Fin.castSucc_injective n (congrArg Prod.snd h))
    have hsub : (Finset.univ.filter (fun p : Fin n × Fin n ↦ B p.1 p.2 = 1)).image f ⊆
        Finset.univ.filter (fun q : Fin (n + 1) × Fin (n + 1) ↦ A q.1 q.2 = 1) := by
      intro q hq; rw [Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    exact (Finset.card_image_of_injective _ hfinj).symm.trans_le (Finset.card_le_card hsub)
  exact (alpha_le_onesCount hB01 hBminor).trans hBones

/-- Submatrix lower bound for the odd middle case: $3k + 1 \le \alpha(k, 2k + 1)$ for all
$k \ge 2$. -/
theorem three_mul_add_one_le_alpha_odd_mid {k : ℕ} (hk : 2 ≤ k) :
    3 * k + 1 ≤ alpha k (2 * k + 1) := by
  rw [← alpha_even_mid hk]
  exact alpha_le_alpha_succ (by omega) (by omega)

/-- Sharp asymptotic slope of the odd middle extremal function:
$\lim_{k \to \infty} \alpha(k, 2k + 1) / k = 3$. -/
theorem tendsto_alpha_odd_mid_div_atTop :
    Filter.Tendsto (fun k : ℕ ↦ (alpha k (2 * k + 1) : ℝ) / (k : ℝ)) Filter.atTop (nhds 3) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a, ha_gt⟩ := exists_nat_gt (max (2 / ε) 1)
  have ha1_real : (1 : ℝ) < (a : ℝ) := (le_max_right _ _).trans_lt ha_gt
  have ha1 : 1 ≤ a := by exact_mod_cast ha1_real.le
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have ha_eps : 2 / ε < (a : ℝ) := (le_max_left _ _).trans_lt ha_gt
  have h1_div_a : 1 / (a : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ ha_pos zero_lt_two]
    have := (div_lt_iff₀ hε).mp ha_eps
    linarith
  let M : ℕ := 1 + ∑ r : Fin a, trialGenConst a r
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 2 (2 * (M : ℝ) / ((a : ℝ) * ε)))
  have hN2_real : (2 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
  have hN2 : 2 ≤ N := by exact_mod_cast hN2_real.le
  have hN_eps : 2 * (M : ℝ) / ((a : ℝ) * ε) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
  refine ⟨N, fun k hkN ↦ ?_⟩
  have hk2 : 2 ≤ k := hN2.trans hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hlow_nat : 3 * k ≤ alpha k (2 * k + 1) :=
      (by omega : 3 * k ≤ 3 * k + 1).trans (three_mul_add_one_le_alpha_odd_mid hk2)
    have hlow_real : 3 * (k : ℝ) ≤ (alpha k (2 * k + 1) : ℝ) := by exact_mod_cast hlow_nat
    have h3_le : (3 : ℝ) ≤ (alpha k (2 * k + 1) : ℝ) / (k : ℝ) :=
      (le_div_iff₀ hk_pos).mpr hlow_real
    linarith
  · have hCr_le_M : trialGenConst a ⟨k % a, Nat.mod_lt k ha1⟩ ≤ M := by
      dsimp [M]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨k % a, Nat.mod_lt k ha1⟩ : Fin a))).trans (Nat.le_add_left _ 1)
    have hCr_real : (trialGenConst a ⟨k % a, Nat.mod_lt k ha1⟩ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hCr_le_M
    have hup := alpha_odd_mid_cast_le_trialGenConst ha1 (by omega : 1 ≤ k)
    have hup' : (alpha k (2 * k + 1) : ℝ) ≤
        ((3 * (a : ℝ) + 1) * (k : ℝ) + (M : ℝ)) / (a : ℝ) :=
      hup.trans (div_le_div_of_nonneg_right (by linarith) ha_pos.le)
    have hdiv_le : (alpha k (2 * k + 1) : ℝ) / (k : ℝ) ≤
        3 + 1 / (a : ℝ) + (M : ℝ) / ((a : ℝ) * (k : ℝ)) := by
      have h1 : (alpha k (2 * k + 1) : ℝ) / (k : ℝ) ≤
          (((3 * (a : ℝ) + 1) * (k : ℝ) + (M : ℝ)) / (a : ℝ)) / (k : ℝ) :=
        div_le_div_of_nonneg_right hup' hk_pos.le
      have h2 : (((3 * (a : ℝ) + 1) * (k : ℝ) + (M : ℝ)) / (a : ℝ)) / (k : ℝ) =
          3 + 1 / (a : ℝ) + (M : ℝ) / ((a : ℝ) * (k : ℝ)) := by
        field_simp
      linarith
    have hM_lt : (M : ℝ) / ((a : ℝ) * (k : ℝ)) < ε / 2 := by
      have hak_pos : 0 < (a : ℝ) * (k : ℝ) := mul_pos ha_pos hk_pos
      have hae_pos : 0 < (a : ℝ) * ε := mul_pos ha_pos hε
      rw [div_lt_div_iff₀ hak_pos zero_lt_two]
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
      have h1 : 2 * (M : ℝ) < (N : ℝ) * ((a : ℝ) * ε) := (div_lt_iff₀ hae_pos).mp hN_eps
      have h2 : (N : ℝ) * ((a : ℝ) * ε) ≤ (k : ℝ) * ((a : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right hNk hae_pos.le
      linarith
    linarith

end GeneralAsymptotics

end Papers.arxiv_2011_15010
