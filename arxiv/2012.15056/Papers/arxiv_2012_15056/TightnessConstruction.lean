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

public import Papers.arxiv_2012_15056.OnlineColoring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Star-of-Pairs Construction for Section 3.3 Tightness Analysis

This module formalizes Section 3.3 (*Tightness of Analysis*, `main.tex:298-313`) of Debarsho
Sannyasi, *"Improved Approximation Algorithms for Weighted Edge Coloring of Graphs"*
(`arXiv:2012.15056`):

- **Unified star-of-pairs construction** (`TightVertex`, `TightEdge`, `tightGraph`, `tightArrival`):
  for `k ≥ 2`, `k` disjoint pairs `(u_i, v_i)` receive parallel edges first, followed by parallel
  edges connecting a new hub vertex `w` to each `u_i` in order `i = 0, ..., k - 1`, forcing the
  least-unused-color rule to stack the hub blocks contiguously on top of the pair blocks.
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

/-! ### Exact bin-count helpers for NEXT-FIT gadgets -/

/-- Total number of NEXT-FIT bins (closed plus open) on item list `l`. -/
noncomputable def nextFitCount (l : List ℝ) : ℕ :=
  nextFitClosedCount l + nextFitOpenCount l

/-- The empty list uses `0` NEXT-FIT bins. -/
@[simp] theorem nextFitCount_nil : nextFitCount [] = 0 := by
  simp [nextFitCount]

private theorem nextFitCount_singleton (x : ℝ) : nextFitCount [x] = 1 := by
  simp [nextFitCount]

private theorem nextFitCount_append_singleton (l : List ℝ) (x : ℝ) :
    nextFitCount (l ++ [x]) =
      match nextFitHeadSum l with
      | none => 1
      | some s => by
        classical
        exact if s + x ≤ 1 then nextFitCount l else nextFitCount l + 1 := by
  classical
  simp only [nextFitCount, nextFitClosedCount_append_singleton, nextFitOpenCount_append_singleton]
  cases h : nextFitHeadSum l with
  | none =>
    have hl : l = [] := by
      by_contra hne
      have hsome := (nextFitHeadSum_isSome_iff l).2 hne
      rw [h] at hsome
      simp at hsome
    subst hl
    simp
  | some s =>
    have hne : l ≠ [] := (nextFitHeadSum_isSome_iff l).1 (by simp [h])
    rw [nextFitOpenCount_of_ne_nil hne]
    dsimp only
    split_ifs <;> rfl

/-- Sum of NEXT-FIT bin counts across all item classes `i : κ`. -/
noncomputable def classBinSum {α : Type*} {κ : Type*} [Fintype κ]
    (w : α → ℝ) (cls : ℝ → κ) (es : List α) : ℕ := by
  classical
  exact ∑ i : κ, nextFitCount ((es.filter fun e ↦ cls (w e) = i).map w)

private theorem classBinSum_nil {α : Type*} {κ : Type*} [Fintype κ] (w : α → ℝ) (cls : ℝ → κ) :
    classBinSum w cls [] = 0 := by
  classical
  simp [classBinSum, nextFitCount_nil]

private theorem classBinSum_map {α β : Type*} {κ : Type*} [Fintype κ]
    (f : α → β) (w : β → ℝ) (cls : ℝ → κ) (l : List α) :
    classBinSum w cls (l.map f) = classBinSum (w ∘ f) cls l := by
  classical
  simp only [classBinSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.filter_map, List.map_map]
  rfl

/-- Pointwise sum formula for `classBinSum` with a decidable class equality. -/
theorem classBinSum_eq_sum {α : Type*} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : α → ℝ) (cls : ℝ → κ) (es : List α) :
    classBinSum w cls es =
      ∑ i : κ, nextFitCount ((es.filter fun e ↦ decide (cls (w e) = i)).map w) := by
  classical
  simp only [classBinSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  apply List.filter_congr
  intro e _
  simp

/-- For a single item class (`Unit`), `classBinSum` reduces to `nextFitCount (es.map w)`. -/
theorem classBinSum_unit_eq {α : Type*} (w : α → ℝ) (es : List α) :
    classBinSum w (fun _ ↦ ()) es = nextFitCount (es.map w) := by
  rw [classBinSum_eq_sum]
  simp

/-- Alternating list of `n` copies of `[x, y]`. -/
def nfAlt (x y : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => nfAlt x y n ++ [x, y]

/-- NEXT-FIT uses `2 * n` bins on `nfAlt x y n` whenever `1 < x + y`. -/
theorem nfAlt_spec {x y : ℝ} (hgt : 1 < x + y) (n : ℕ) :
    nextFitCount (nfAlt x y n) = 2 * n ∧
      nextFitHeadSum (nfAlt x y n) = if n = 0 then none else some y := by
  induction n with
  | zero => simp [nfAlt, nextFitCount_nil]
  | succ n ih =>
    rcases ih with ⟨hcnt, hhead⟩
    have happ : nfAlt x y (n + 1) = (nfAlt x y n ++ [x]) ++ [y] := by
      simp [nfAlt, List.append_assoc]
    rw [happ]
    have hnot_xy : ¬ (x + y ≤ 1) := by linarith
    have hnot_yx : ¬ (y + x ≤ 1) := by linarith
    by_cases hn : n = 0
    · subst hn
      simp only [nfAlt, List.nil_append]
      rw [nextFitCount_append_singleton, nextFitHeadSum_append_singleton]
      simp [nextFitHeadSum_singleton, hnot_xy, nextFitCount_singleton]
    · simp only [hn, ↓reduceIte] at hhead
      have hcnt1 : nextFitCount (nfAlt x y n ++ [x]) = 2 * n + 1 := by
        rw [nextFitCount_append_singleton, hhead]
        simp [hnot_yx, hcnt]
      have hhead1 : nextFitHeadSum (nfAlt x y n ++ [x]) = some x := by
        rw [nextFitHeadSum_append_singleton, hhead]
        simp [hnot_yx]
      rw [nextFitCount_append_singleton, hhead1, nextFitHeadSum_append_singleton, hhead1]
      simp only [hnot_xy, ↓reduceIte, hcnt1, Nat.succ_ne_zero]
      exact ⟨by omega, trivial⟩

private theorem nextFitCount_append_replicate {d : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (hdle : (d : ℝ) * x ≤ 1) {l : List ℝ}
    (hstart : nextFitHeadSum l = none ∨ ∃ s, nextFitHeadSum l = some s ∧ ¬ (s + x ≤ 1))
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    nextFitCount (l ++ List.replicate j x) = nextFitCount l + 1 ∧
      nextFitHeadSum (l ++ List.replicate j x) = some ((j : ℝ) * x) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.zero_add, List.replicate_one, Nat.cast_one, one_mul]
      rw [nextFitCount_append_singleton, nextFitHeadSum_append_singleton]
      rcases hstart with hnone | ⟨s, hs, hnofit⟩
      · have hl : l = [] := by
          by_contra hne
          have hsome := (nextFitHeadSum_isSome_iff l).2 hne
          rw [hnone] at hsome
          simp at hsome
        subst hl
        simp [nextFitCount_nil]
      · simp [hs, hnofit]
    · have hj1' : 1 ≤ j := by omega
      rcases ih hj1' (by omega) with ⟨hcnt, hhead⟩
      have hrep : l ++ List.replicate (j + 1) x = (l ++ List.replicate j x) ++ [x] := by
        rw [List.replicate_succ', List.append_assoc]
      rw [hrep, nextFitCount_append_singleton, nextFitHeadSum_append_singleton, hhead]
      have hfit : (j : ℝ) * x + x ≤ 1 := by
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.2 hjd
        have hmul : ((j + 1 : ℕ) : ℝ) * x ≤ (d : ℝ) * x :=
          mul_le_mul_of_nonneg_right hle hx0
        push_cast at hmul
        linarith
      simp only [hfit, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      exact ⟨hcnt, by congr 1; ring⟩

/-- NEXT-FIT uses exactly `r` bins on `d * r` copies of `x` when `d * x ≤ 1 < (d + 1) * x`. -/
theorem nextFitCount_replicate_mul {d : ℕ} {x : ℝ} (hd : 1 ≤ d) (hx0 : 0 ≤ x)
    (hdle : (d : ℝ) * x ≤ 1) (hdgt : 1 < ((d + 1 : ℕ) : ℝ) * x) (r : ℕ) :
    nextFitCount (List.replicate (d * r) x) = r ∧
      (0 < r → nextFitHeadSum (List.replicate (d * r) x) = some ((d : ℝ) * x)) := by
  induction r with
  | zero => simp [nextFitCount_nil]
  | succ r ih =>
    rcases ih with ⟨hcnt, hhead⟩
    have hsplit : List.replicate (d * (r + 1)) x =
        List.replicate (d * r) x ++ List.replicate d x := by
      rw [Nat.mul_succ, ← List.replicate_add]
    rw [hsplit]
    have hstart :
        nextFitHeadSum (List.replicate (d * r) x) = none ∨
        ∃ s, nextFitHeadSum (List.replicate (d * r) x) = some s ∧ ¬ (s + x ≤ 1) := by
      by_cases hr : r = 0
      · subst hr; exact Or.inl (by simp)
      · refine Or.inr ⟨(d : ℝ) * x, hhead (Nat.pos_of_ne_zero hr), ?_⟩
        push_cast at hdgt
        linarith
    rcases nextFitCount_append_replicate hx0 hdle hstart hd (le_refl d) with ⟨hc, hh⟩
    exact ⟨by rw [hc, hcnt], fun _ ↦ hh⟩

/-! ### Contiguous-block execution invariant for `onlineRun` on a single pair -/

private structure PairContigInv {V : Type u} {E : Type v} {κ : Type*} [Fintype κ]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (a b : V) (R : ℕ) (st₀ : OnlineState V E κ)
    (es : List E) (st : OnlineState V E κ) : Prop where
  used_a : st.usedColors a = st₀.usedColors a ∪ Finset.Ico R (R + classBinSum w cls es)
  used_b : st.usedColors b = st₀.usedColors b ∪ Finset.Ico R (R + classBinSum w cls es)
  used_other : ∀ v, v ≠ a → v ≠ b → st.usedColors v = st₀.usedColors v
  open_other : ∀ p i, p ≠ s(a, b) → st.openColor p i = st₀.openColor p i
  open_isSome : ∀ i,
    (st.openColor s(a, b) i).isSome ↔ (by classical exact (es.filter fun e ↦ cls (w e) = i) ≠ [])
  open_inj : ∀ i₁ i₂ c,
    st.openColor s(a, b) i₁ = some c → st.openColor s(a, b) i₂ = some c → i₁ = i₂
  open_spec : ∀ i c, st.openColor s(a, b) i = some c →
    c < R + classBinSum w cls es ∧ st.load a c = st.load b c ∧
      some (st.load a c) =
        nextFitHeadSum (by classical exact (es.filter fun e ↦ cls (w e) = i).map w)
  color_range : ∀ c ∈ Finset.Ico R (R + classBinSum w cls es), ∃ e ∈ es, st.colorOf e = some c

private theorem union_range_ico (R N : ℕ) :
    Finset.range R ∪ Finset.Ico R (R + N) = Finset.range (R + N) := by
  ext c
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem insert_ico_right (R N : ℕ) :
    insert (R + N) (Finset.Ico R (R + N)) = Finset.Ico R (R + (N + 1)) := by
  ext c
  simp only [Finset.mem_insert, Finset.mem_Ico]
  omega

private theorem pairContigInv_nil {V : Type u} {E : Type v} {κ : Type*} [Fintype κ]
    (G : Combinatorics.Multigraph V E) (w : E → ℝ) (cls : ℝ → κ)
    (a b : V) (R : ℕ) (st₀ : OnlineState V E κ)
    (hopen : ∀ i, st₀.openColor s(a, b) i = none) :
    PairContigInv G w cls a b R st₀ [] st₀ := by
  classical
  refine
    { used_a := by simp [classBinSum_nil]
      used_b := by simp [classBinSum_nil]
      used_other := fun _ _ _ ↦ rfl
      open_other := fun _ _ _ ↦ rfl
      open_isSome := fun i ↦ by simp [hopen i]
      open_inj := fun i₁ _ _ h₁ _ ↦ by simp [hopen i₁] at h₁
      open_spec := fun i _ h ↦ by simp [hopen i] at h
      color_range := fun c hc ↦ by simp [classBinSum_nil] at hc }

private theorem pairContigInv_open_new {V : Type u} {E : Type v} {κ : Type*} [Fintype κ]
    [DecidableEq V] [DecidableEq E] [DecidableEq κ]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {cls : ℝ → κ}
    {a b : V} {R : ℕ} {st₀ : OnlineState V E κ}
    {es : List E} {st : OnlineState V E κ}
    (hinv : PairContigInv G w cls a b R st₀ es st)
    {e : E} (he_not : e ∉ es) (he_ends : G.ends e = s(a, b))
    (hleast : leastNotIn (unionUsed st (G.ends e)) = R + classBinSum w cls es)
    (hN' : classBinSum w cls (es ++ [e]) = classBinSum w cls es + 1)
    (hhead_new : nextFitHeadSum
      (by classical exact ((es ++ [e]).filter fun e' ↦ cls (w e') = cls (w e)).map w) =
      some (w e))
    (closed' : V → Finset ℕ) :
    let c' := leastNotIn (unionUsed st (G.ends e))
    PairContigInv G w cls a b R st₀ (es ++ [e])
      { colorOf := fun e' ↦ if e' = e then some c' else st.colorOf e'
        openColor := fun p' i' ↦
          if p' = G.ends e ∧ i' = cls (w e) then some c' else st.openColor p' i'
        usedColors := fun v ↦
          if v ∈ G.ends e then insert c' (st.usedColors v) else st.usedColors v
        closedColors := closed'
        load := fun v c'' ↦ if v ∈ G.ends e ∧ c'' = c' then w e else st.load v c'' } := by
  classical
  dsimp only
  set N := classBinSum w cls es
  have hmem_a : a ∈ G.ends e := by rw [he_ends]; exact Sym2.mem_mk_left a b
  have hmem_b : b ∈ G.ends e := by rw [he_ends]; exact Sym2.mem_mk_right a b
  have hfilter_other : ∀ i : κ, cls (w e) ≠ i →
      ((es ++ [e]).filter fun e' ↦ cls (w e') = i).map w =
        (es.filter fun e' ↦ cls (w e') = i).map w := fun i hne ↦ by
    simp [List.filter_append, hne]
  refine
    { used_a := by
        dsimp only
        rw [hN', hleast]
        simp only [hmem_a, ↓reduceIte, hinv.used_a, ← Finset.union_insert]
        exact congrArg (st₀.usedColors a ∪ ·) (insert_ico_right R N)
      used_b := by
        dsimp only
        rw [hN', hleast]
        simp only [hmem_b, ↓reduceIte, hinv.used_b, ← Finset.union_insert]
        exact congrArg (st₀.usedColors b ∪ ·) (insert_ico_right R N)
      used_other := fun v hva hvb ↦ by
        dsimp only
        have hnot : v ∉ G.ends e := by
          rw [he_ends, Sym2.mem_iff]; push Not; exact ⟨hva, hvb⟩
        simp only [hnot, ↓reduceIte]
        exact hinv.used_other v hva hvb
      open_other := fun p i hp ↦ by
        dsimp only
        have hnot : ¬ (p = G.ends e ∧ i = cls (w e)) := fun h ↦ hp (h.1.trans he_ends)
        simp only [hnot, ↓reduceIte]
        exact hinv.open_other p i hp
      open_isSome := fun i ↦ by
        dsimp only
        by_cases hi : i = cls (w e)
        · subst hi; simp [he_ends]
        · have hnot : ¬ (s(a, b) = G.ends e ∧ i = cls (w e)) := fun h ↦ hi h.2
          have hnot' : cls (w e) ≠ i := fun h ↦ hi h.symm
          simp only [hnot, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
            decide_eq_true_eq, hnot', List.append_nil]
          exact hinv.open_isSome i
      open_inj := fun i₁ i₂ c h₁ h₂ ↦ by
        dsimp only at h₁ h₂
        rw [hleast] at h₁ h₂
        by_cases hi₁ : i₁ = cls (w e) <;> by_cases hi₂ : i₂ = cls (w e)
        · exact hi₁.trans hi₂.symm
        · subst hi₁
          simp only [he_ends, and_self, ↓reduceIte, Option.some.injEq] at h₁
          have hnot₂ : ¬ (s(a, b) = G.ends e ∧ i₂ = cls (w e)) := fun h ↦ hi₂ h.2
          simp only [hnot₂, ↓reduceIte] at h₂
          have hlt := (hinv.open_spec i₂ c h₂).1
          omega
        · subst hi₂
          simp only [he_ends, and_self, ↓reduceIte, Option.some.injEq] at h₂
          have hnot₁ : ¬ (s(a, b) = G.ends e ∧ i₁ = cls (w e)) := fun h ↦ hi₁ h.2
          simp only [hnot₁, ↓reduceIte] at h₁
          have hlt := (hinv.open_spec i₁ c h₁).1
          omega
        · have hnot₁ : ¬ (s(a, b) = G.ends e ∧ i₁ = cls (w e)) := fun h ↦ hi₁ h.2
          have hnot₂ : ¬ (s(a, b) = G.ends e ∧ i₂ = cls (w e)) := fun h ↦ hi₂ h.2
          simp only [hnot₁, ↓reduceIte] at h₁
          simp only [hnot₂, ↓reduceIte] at h₂
          exact hinv.open_inj i₁ i₂ c h₁ h₂
      open_spec := fun i c hc ↦ by
        dsimp only at hc ⊢
        rw [hleast] at hc ⊢
        rw [hN']
        by_cases hi : i = cls (w e)
        · subst hi
          simp only [he_ends, and_self, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          refine ⟨by omega, by simp [hmem_a, hmem_b], ?_⟩
          simp only [hmem_a, and_self, ↓reduceIte]
          convert hhead_new.symm
        · have hnot : ¬ (s(a, b) = G.ends e ∧ i = cls (w e)) := fun h ↦ hi h.2
          have hnot' : cls (w e) ≠ i := fun h ↦ hi h.symm
          simp only [hnot, ↓reduceIte] at hc
          rcases hinv.open_spec i c hc with ⟨hlt, hload_eq, hhead_eq⟩
          have hcne : c ≠ R + N := by omega
          refine ⟨by omega, by simp [hcne, hload_eq], ?_⟩
          simp only [hcne, and_false, ↓reduceIte]
          rw [hhead_eq]
          congr 2
          rw [List.filter_append]
          simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hnot', ↓reduceIte,
            List.append_nil]
      color_range := fun c hc ↦ by
        dsimp only
        rw [hN', Finset.mem_Ico] at hc
        by_cases htop : c = R + N
        · subst htop
          exact ⟨e, by simp, by simp [hleast]⟩
        · have hcin : c ∈ Finset.Ico R (R + N) := Finset.mem_Ico.2 ⟨hc.1, by omega⟩
          rcases hinv.color_range c hcin with ⟨e', he'mem, he'col⟩
          have hne : e' ≠ e := fun h ↦ he_not (h ▸ he'mem)
          exact ⟨e', List.mem_append_left _ he'mem, by simp [hne, he'col]⟩ }

private theorem pairContigInv_step {V : Type u} {E : Type v} {κ : Type*} [Fintype κ]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {cls : ℝ → κ}
    {a b : V} {R : ℕ} {st₀ : OnlineState V E κ}
    (hR : st₀.usedColors a ∪ st₀.usedColors b = Finset.range R)
    {es : List E} {st : OnlineState V E κ}
    (hinv : PairContigInv G w cls a b R st₀ es st)
    {e : E} (he_not : e ∉ es) (he_ends : G.ends e = s(a, b)) :
    PairContigInv G w cls a b R st₀ (es ++ [e]) (onlineStep G w cls st e) := by
  classical
  set N : ℕ := classBinSum w cls es
  have hunion : unionUsed st s(a, b) = Finset.range (R + N) := by
    rw [unionUsed_mk, hinv.used_a, hinv.used_b]
    calc
      (st₀.usedColors a ∪ Finset.Ico R (R + N)) ∪ (st₀.usedColors b ∪ Finset.Ico R (R + N))
        = (st₀.usedColors a ∪ st₀.usedColors b) ∪ Finset.Ico R (R + N) := by
            ext c; simp only [Finset.mem_union]; tauto
      _ = Finset.range R ∪ Finset.Ico R (R + N) := by rw [hR]
      _ = Finset.range (R + N) := union_range_ico R N
  have hleast : leastNotIn (unionUsed st (G.ends e)) = R + N := by
    rw [he_ends, hunion, leastNotIn_range]
  have hfilter_upd : ∀ i : κ,
      ((es ++ [e]).filter fun e' ↦ cls (w e') = i).map w =
        if cls (w e) = i then ((es.filter fun e' ↦ cls (w e') = i).map w) ++ [w e]
        else (es.filter fun e' ↦ cls (w e') = i).map w := fun i ↦ by
    simp only [List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true_eq]
    split_ifs <;> simp
  have hmem_a : a ∈ G.ends e := by rw [he_ends]; exact Sym2.mem_mk_left a b
  have hmem_b : b ∈ G.ends e := by rw [he_ends]; exact Sym2.mem_mk_right a b
  have hsum_add : ∀ d : ℕ,
      nextFitCount (((es.filter fun e' ↦ cls (w e') = cls (w e)).map w) ++ [w e]) =
        nextFitCount ((es.filter fun e' ↦ cls (w e') = cls (w e)).map w) + d →
      classBinSum w cls (es ++ [e]) = N + d := by
    intro d hd
    simp only [N, classBinSum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cls (w e))),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (cls (w e)))]
    have hrest :
        ∑ i ∈ Finset.univ.erase (cls (w e)),
          nextFitCount (((es ++ [e]).filter fun e' ↦ cls (w e') = i).map w) =
        ∑ i ∈ Finset.univ.erase (cls (w e)),
          nextFitCount ((es.filter fun e' ↦ cls (w e') = i).map w) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : cls (w e) ≠ i := (Finset.mem_erase.1 hi).1.symm
      rw [hfilter_upd i]
      simp [hne]
    rw [hrest, hfilter_upd (cls (w e))]
    simp only [↓reduceIte, hd]
    omega
  cases hopen : st.openColor (G.ends e) (cls (w e)) with
  | none =>
    have hnil : (es.filter fun e' ↦ cls (w e') = cls (w e)) = [] := by
      by_contra hne
      have := (hinv.open_isSome (cls (w e))).2 hne
      rw [← he_ends, hopen] at this
      simp at this
    have hN' : classBinSum w cls (es ++ [e]) = N + 1 := by
      apply hsum_add 1
      rw [hnil]
      simp [nextFitCount_nil, nextFitCount_singleton]
    have hhead_new :
        nextFitHeadSum (((es ++ [e]).filter fun e' ↦ cls (w e') = cls (w e)).map w) =
          some (w e) := by
      rw [hfilter_upd (cls (w e))]
      simp [hnil]
    rw [onlineStep_of_openColor_none G w cls st e hopen]
    exact pairContigInv_open_new hinv he_not he_ends hleast hN' hhead_new st.closedColors
  | some c =>
    have hopen_ab : st.openColor s(a, b) (cls (w e)) = some c := he_ends ▸ hopen
    rcases hinv.open_spec (cls (w e)) c hopen_ab with ⟨hc_lt, hload_ab, hhead_eq⟩
    set s : ℝ := st.load a c
    have hs_head :
        nextFitHeadSum ((es.filter fun e' ↦ cls (w e') = cls (w e)).map w) = some s :=
      hhead_eq.symm
    have hload_v : ∀ v ∈ G.ends e, st.load v c = s := by
      intro v hv
      rw [he_ends, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · rfl
      · exact hload_ab.symm
    by_cases hfit : ∀ v ∈ G.ends e, st.load v c + w e ≤ 1
    · have hs_fit : s + w e ≤ 1 := by simpa [hload_v a hmem_a] using hfit a hmem_a
      have hN' : classBinSum w cls (es ++ [e]) = N := by
        simpa using hsum_add 0 (by rw [nextFitCount_append_singleton, hs_head]; simp [hs_fit])
      rw [onlineStep_of_openColor_some_fit G w cls st e hopen hfit]
      refine
        { used_a := by dsimp only; rw [hN']; exact hinv.used_a
          used_b := by dsimp only; rw [hN']; exact hinv.used_b
          used_other := hinv.used_other
          open_other := hinv.open_other
          open_isSome := fun i ↦ by
            dsimp only
            by_cases hi : cls (w e) = i
            · subst hi; simp [hopen_ab]
            · simp only [List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true_eq,
                hi, ↓reduceIte, List.append_nil]
              exact hinv.open_isSome i
          open_inj := hinv.open_inj
          open_spec := fun i c₁ hc₁ ↦ by
            dsimp only at hc₁ ⊢
            rw [hN']
            rcases hinv.open_spec i c₁ hc₁ with ⟨hlt, hle, hhe⟩
            by_cases hi : cls (w e) = i
            · subst hi
              have hceq : c₁ = c := Option.some.inj (hc₁.symm.trans hopen_ab)
              subst hceq
              refine ⟨hlt, by simp [hmem_a, hmem_b, hle], ?_⟩
              rw [hfilter_upd (cls (w e))]
              simp [nextFitHeadSum_append_singleton, hs_head, hmem_a, hs_fit, s]
            · have hc₁_ne : c₁ ≠ c := fun heq ↦ hi (hinv.open_inj _ _ _ hopen_ab (heq ▸ hc₁))
              refine ⟨hlt, by simp [hc₁_ne, hle], ?_⟩
              rw [hfilter_upd i]
              simpa [hi, hc₁_ne] using hhe
          color_range := fun c₁ hc₁ ↦ by
            dsimp only
            rw [hN'] at hc₁
            rcases hinv.color_range c₁ hc₁ with ⟨e', he'mem, he'col⟩
            have hne : e' ≠ e := fun h ↦ he_not (h ▸ he'mem)
            exact ⟨e', List.mem_append_left _ he'mem, by simp [hne, he'col]⟩ }
    · have hs_nofit : ¬ (s + w e ≤ 1) := fun hle ↦ hfit fun v hv ↦ by rwa [hload_v v hv]
      have hN' : classBinSum w cls (es ++ [e]) = N + 1 := by
        apply hsum_add 1
        rw [nextFitCount_append_singleton, hs_head]
        simp [hs_nofit]
      have hhead_new :
          nextFitHeadSum (((es ++ [e]).filter fun e' ↦ cls (w e') = cls (w e)).map w) =
            some (w e) := by
        rw [hfilter_upd (cls (w e))]
        simp [nextFitHeadSum_append_singleton, hs_head, hs_nofit]
      rw [onlineStep_of_openColor_some_nofit G w cls st e hopen hfit]
      exact pairContigInv_open_new hinv he_not he_ends hleast hN' hhead_new
        (fun v ↦ if v ∈ G.ends e then insert c (st.closedColors v) else st.closedColors v)

private theorem run_pair_block {V : Type u} {E : Type v} {κ : Type*} [Fintype κ]
    {G : Combinatorics.Multigraph V E} {w : E → ℝ} {cls : ℝ → κ}
    {a b : V} {R : ℕ} {st₀ : OnlineState V E κ}
    (hR : st₀.usedColors a ∪ st₀.usedColors b = Finset.range R)
    (hopen : ∀ i, st₀.openColor s(a, b) i = none)
    {es : List E} (hnd : es.Nodup) (hends : ∀ e ∈ es, G.ends e = s(a, b)) :
    PairContigInv G w cls a b R st₀ es (es.foldl (onlineStep G w cls) st₀) := by
  induction es using List.reverseRecOn with
  | nil => exact pairContigInv_nil G w cls a b R st₀ hopen
  | append_singleton l e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hnd_l : l.Nodup := (List.nodup_append.1 hnd).1
    have he_not : e ∉ l := fun h ↦ (List.nodup_append.1 hnd).2.2 e h e List.mem_cons_self rfl
    have hl_ends : ∀ e' ∈ l, G.ends e' = s(a, b) := fun e' he' ↦
      hends e' (List.mem_append_left _ he')
    have he_ends : G.ends e = s(a, b) := hends e (by simp)
    exact pairContigInv_step hR (ih hnd_l hl_ends) he_not he_ends

/-! ### Compositional `CanPackInBins` helpers -/

private theorem canPackInBins_union_disjoint {E : Type*} [DecidableEq E]
    {s₁ s₂ : Finset E} (hdisj : Disjoint s₁ s₂) {w : E → ℝ} {m₁ m₂ : ℕ}
    (h₁ : CanPackInBins s₁ w m₁) (h₂ : CanPackInBins s₂ w m₂) :
    CanPackInBins (s₁ ∪ s₂) w (m₁ + m₂) := by
  classical
  rw [canPackInBins_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨f₁, hf₁_lt, hf₁_sum⟩
  rcases h₂ with ⟨f₂, hf₂_lt, hf₂_sum⟩
  refine ⟨fun e ↦ if e ∈ s₁ then f₁ e else m₁ + f₂ e, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with h | h
    · simp only [h, ↓reduceIte]
      have := hf₁_lt e h
      omega
    · have hnot : e ∉ s₁ := Finset.disjoint_right.1 hdisj h
      simp only [hnot, ↓reduceIte]
      have := hf₂_lt e h
      omega
  · intro b hb
    by_cases hbm : b < m₁
    · have hfilt : (s₁ ∪ s₂).filter (fun e ↦ (if e ∈ s₁ then f₁ e else m₁ + f₂ e) = b) =
          s₁.filter (fun e ↦ f₁ e = b) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨he₁ | he₂, hfb⟩
          · simp only [he₁, ↓reduceIte] at hfb; exact ⟨he₁, hfb⟩
          · have hnot : e ∉ s₁ := Finset.disjoint_right.1 hdisj he₂
            simp only [hnot, ↓reduceIte] at hfb
            omega
        · rintro ⟨he₁, hfb⟩
          exact ⟨Or.inl he₁, by simp [he₁, hfb]⟩
      rw [hfilt]
      exact hf₁_sum b hbm
    · have hb2 : b - m₁ < m₂ := by omega
      have hfilt : (s₁ ∪ s₂).filter (fun e ↦ (if e ∈ s₁ then f₁ e else m₁ + f₂ e) = b) =
          s₂.filter (fun e ↦ f₂ e = b - m₁) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨he₁ | he₂, hfb⟩
          · simp only [he₁, ↓reduceIte] at hfb
            have := hf₁_lt e he₁
            omega
          · have hnot : e ∉ s₁ := Finset.disjoint_right.1 hdisj he₂
            simp only [hnot, ↓reduceIte] at hfb
            exact ⟨he₂, by omega⟩
        · rintro ⟨he₂, hfb⟩
          have hnot : e ∉ s₁ := Finset.disjoint_right.1 hdisj he₂
          refine ⟨Or.inr he₂, ?_⟩
          simp only [hnot, ↓reduceIte]
          omega
      rw [hfilt]
      exact hf₂_sum (b - m₁) hb2

private theorem canPackInBins_image_of_inj {E₁ E₂ : Type*} [DecidableEq E₂]
    {s : Finset E₁} {g : E₁ → E₂} (hg : Function.Injective g)
    {w : E₂ → ℝ} {m : ℕ} (h : CanPackInBins s (w ∘ g) m) :
    CanPackInBins (s.image g) w m := by
  classical
  rw [canPackInBins_iff] at h ⊢
  rcases h with ⟨f, hlt, hsum⟩
  let inv : E₂ → ℕ := fun e₂ ↦ if h : ∃ e₁ ∈ s, g e₁ = e₂ then f h.choose else 0
  have hinv_eq : ∀ e₁ ∈ s, inv (g e₁) = f e₁ := fun e₁ he₁ ↦ by
    have hex : ∃ e' ∈ s, g e' = g e₁ := ⟨e₁, he₁, rfl⟩
    simp only [inv, dite_eq_left hex]
    have := hg hex.choose_spec.2
    rw [this]
  refine ⟨inv, ?_, ?_⟩
  · intro e₂ he₂
    rcases Finset.mem_image.1 he₂ with ⟨e₁, he₁, rfl⟩
    rw [hinv_eq e₁ he₁]
    exact hlt e₁ he₁
  · intro b hb
    have hfilt :
        (s.image g).filter (fun e₂ ↦ inv e₂ = b) = (s.filter fun e₁ ↦ f e₁ = b).image g := by
      ext e₂
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e₁, he₁, rfl⟩, hfb⟩
        rw [hinv_eq e₁ he₁] at hfb
        exact ⟨e₁, ⟨he₁, hfb⟩, rfl⟩
      · rintro ⟨e₁, ⟨he₁, hfb⟩, rfl⟩
        exact ⟨⟨e₁, he₁, rfl⟩, by rw [hinv_eq e₁ he₁, hfb]⟩
    rw [hfilt, Finset.sum_image (fun a _ c _ hac ↦ hg hac)]
    exact hsum b hb

private theorem canPackInBins_prod_univ {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₂]
    {k : ℕ} {g : Fin k × E₁ → E₂} (hg : Function.Injective g)
    {w : E₂ → ℝ} {m : ℕ}
    (hblock : ∀ i : Fin k, CanPackInBins (Finset.univ : Finset E₁) (fun j ↦ w (g (i, j))) m) :
    CanPackInBins (Finset.univ.image g) w (k * m) := by
  classical
  have hchoice : ∀ i : Fin k, ∃ f : E₁ → ℕ,
      (∀ j : E₁, f j < m) ∧
        (∀ b < m, ∑ j ∈ Finset.univ.filter (fun j ↦ f j = b), w (g (i, j)) ≤ 1) := fun i ↦ by
    have hi := hblock i
    rw [canPackInBins_iff] at hi
    rcases hi with ⟨f, hlt, hsum⟩
    exact ⟨f, fun j ↦ hlt j (Finset.mem_univ j), hsum⟩
  choose f hflt hfsum using hchoice
  have hprod : CanPackInBins (Finset.univ : Finset (Fin k × E₁)) (w ∘ g) (k * m) := by
    rw [canPackInBins_iff]
    refine ⟨fun p ↦ p.1.1 * m + f p.1 p.2, ?_, ?_⟩
    · intro p _
      have hi : p.1.1 < k := p.1.2
      have hj : f p.1 p.2 < m := hflt p.1 p.2
      nlinarith
    · intro b hb
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        simp [hm0] at hb
      have hdiv : b / m < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      let i₀ : Fin k := ⟨b / m, hdiv⟩
      let r₀ : ℕ := b % m
      have hr₀ : r₀ < m := Nat.mod_lt b hm_pos
      have hfilt : (Finset.univ : Finset (Fin k × E₁)).filter
            (fun p ↦ p.1.1 * m + f p.1 p.2 = b) =
          (Finset.univ.filter fun j : E₁ ↦ f i₀ j = r₀).image (fun j ↦ (i₀, j)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro heq
          have hj : f p.1 p.2 < m := hflt p.1 p.2
          have hdm : (b / m) * m + b % m = b := by rw [mul_comm]; exact Nat.div_add_mod b m
          have hi_eq : p.1.1 = b / m := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 := Nat.mul_le_mul_right m hlt
              rw [Nat.succ_mul] at h1
              omega
            · have h1 := Nat.mul_le_mul_right m hgt
              rw [Nat.succ_mul] at h1
              omega
          have hpi : p.1 = i₀ := Fin.ext hi_eq
          refine ⟨p.2, ?_, Prod.ext hpi.symm rfl⟩
          rw [← hpi]
          dsimp [r₀]
          nlinarith
        · rintro ⟨j, hj, rfl⟩
          dsimp [i₀, r₀] at hj ⊢
          have hdm : (b / m) * m + b % m = b := by rw [mul_comm]; exact Nat.div_add_mod b m
          nlinarith
      rw [hfilt, Finset.sum_image (fun j₁ _ j₂ _ h ↦ by simpa using h)]
      exact hfsum i₀ r₀ hr₀
  exact canPackInBins_image_of_inj hg hprod

/-! ### Unified star-of-pairs tightness multigraph (`main.tex:305-312`) -/

/-- Vertices of the Section 3.3 tightness graph with `k` pairs: `none` is the hub `w`,
`some (i, false)` is `u_i`, and `some (i, true)` is `v_i`. -/
abbrev TightVertex (k : ℕ) : Type := Option (Fin k × Bool)

/-- Hub vertex `w` in `TightVertex k`. -/
abbrev tightHub {k : ℕ} : TightVertex k := none

/-- Left pair vertex `u_i` in `TightVertex k`. -/
abbrev tightLeft {k : ℕ} (i : Fin k) : TightVertex k := some (i, false)

/-- Right pair vertex `v_i` in `TightVertex k`. -/
abbrev tightRight {k : ℕ} (i : Fin k) : TightVertex k := some (i, true)

/-- Edges of the Section 3.3 tightness multigraph: `Sum.inl (i, j)` are the `nPair` parallel edges
between `u_i` and `v_i`, and `Sum.inr (i, j)` are the `nHub` parallel edges between `w` and `u_i`.
-/
abbrev TightEdge (k nPair nHub : ℕ) : Type := (Fin k × Fin nPair) ⊕ (Fin k × Fin nHub)

/-- The Section 3.3 star-of-pairs multigraph with `k` pairs, `nPair` parallel edges per pair
`(u_i, v_i)`, and `nHub` parallel edges per hub link `(w, u_i)`. -/
def tightGraph (k nPair nHub : ℕ) :
    Combinatorics.Multigraph (TightVertex k) (TightEdge k nPair nHub) where
  ends
    | Sum.inl (i, _) => s(tightLeft i, tightRight i)
    | Sum.inr (i, _) => s(tightHub, tightLeft i)

/-- Uniform edge weights on `tightGraph k nPair nHub` given per-block weight profiles `wPair` and
`wHub`. -/
def tightWeight {k nPair nHub : ℕ} (wPair : Fin nPair → ℝ) (wHub : Fin nHub → ℝ) :
    TightEdge k nPair nHub → ℝ
  | Sum.inl (_, j) => wPair j
  | Sum.inr (_, j) => wHub j

/-- `tightWeight wPair wHub` is a unit edge weight whenever `wPair` and `wHub` are unit weights. -/
theorem tightWeight_isUnitEdgeWeight {k nPair nHub : ℕ}
    {wPair : Fin nPair → ℝ} {wHub : Fin nHub → ℝ}
    (hp : ∀ j, IsUnitWeight (wPair j)) (hh : ∀ j, IsUnitWeight (wHub j)) :
    IsUnitEdgeWeight (tightWeight (k := k) wPair wHub) :=
  IsUnitEdgeWeight.of_forall fun e ↦ by
    cases e with
    | inl ij => exact hp ij.2
    | inr ij => exact hh ij.2

/-- Two-phase arrival order of Section 3.3: first all pair blocks `(u_i, v_i)` for
`i = 0, ..., k - 1`, then all hub blocks `(w, u_i)` for `i = 0, ..., k - 1`. -/
def tightArrival (k nPair nHub : ℕ) : List (TightEdge k nPair nHub) :=
  ((List.finRange k).flatMap fun i ↦ (List.finRange nPair).map fun j ↦ Sum.inl (i, j)) ++
  ((List.finRange k).flatMap fun i ↦ (List.finRange nHub).map fun j ↦ Sum.inr (i, j))

/-- `tightGraph k nPair nHub` is loopless. -/
theorem tightGraph_isLoopless (k nPair nHub : ℕ) : (tightGraph k nPair nHub).IsLoopless := by
  rw [Combinatorics.Multigraph.isLoopless_iff]
  intro e hdiag
  cases e with
  | inl ij =>
    simp [tightGraph, Sym2.mk_isDiag_iff] at hdiag
  | inr ij =>
    simp [tightGraph, Sym2.mk_isDiag_iff] at hdiag

/-- For `2 ≤ k`, `tightGraph k nPair nHub` has maximum underlying simple degree at most `k`. -/
theorem tightGraph_hasMaxSimpleDegree {k : ℕ} (hk : 2 ≤ k) (nPair nHub : ℕ) :
    HasMaxSimpleDegree (tightGraph k nPair nHub) k := by
  classical
  rw [hasMaxSimpleDegree_iff]
  intro v
  cases v with
  | none =>
    have hsub : Finset.univ.filter (fun u ↦ (tightGraph k nPair nHub).Adj none u) ⊆
        Finset.univ.image tightLeft := by
      intro u hu
      rcases (tightGraph k nPair nHub).adj_iff.1 (Finset.mem_filter.1 hu).2 with ⟨_, e, he⟩
      cases e with
      | inl ij =>
        simp only [tightGraph, Sym2.eq_iff] at he
        rcases he with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
      | inr ij =>
        simp only [tightGraph, Sym2.eq_iff] at he
        rcases he with ⟨_, rfl⟩ | ⟨_, h⟩
        · exact Finset.mem_image_of_mem tightLeft (Finset.mem_univ ij.1)
        · simp at h
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  | some p =>
    rcases p with ⟨i, b⟩
    cases b with
    | false =>
      have hsub : Finset.univ.filter (fun u ↦ (tightGraph k nPair nHub).Adj (tightLeft i) u) ⊆
          ({tightHub, tightRight i} : Finset (TightVertex k)) := by
        intro u hu
        rcases (tightGraph k nPair nHub).adj_iff.1 (Finset.mem_filter.1 hu).2 with ⟨_, e, he⟩
        cases e with
        | inl ij =>
          simp only [tightGraph, Sym2.eq_iff] at he
          rcases he with ⟨h1, rfl⟩ | ⟨_, h2⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rw [h1.1]
            simp
          · simp at h2
        | inr ij =>
          simp only [tightGraph, Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨rfl, _⟩
          · simp at h1
          · simp
      exact (Finset.card_le_card hsub).trans ((Finset.card_le_two).trans hk)
    | true =>
      have hsub : Finset.univ.filter (fun u ↦ (tightGraph k nPair nHub).Adj (tightRight i) u) ⊆
          ({tightLeft i} : Finset (TightVertex k)) := by
        intro u hu
        rcases (tightGraph k nPair nHub).adj_iff.1 (Finset.mem_filter.1 hu).2 with ⟨_, e, he⟩
        cases e with
        | inl ij =>
          simp only [tightGraph, Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨rfl, h2⟩
          · simp at h1
          · simp only [Option.some.injEq, Prod.mk.injEq] at h2
            rw [h2.1]
            simp
        | inr ij =>
          simp only [tightGraph, Sym2.eq_iff] at he
          rcases he with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
      exact (Finset.card_le_card hsub).trans (by simp; omega)

private theorem incidentEdges_tightHub (k nPair nHub : ℕ) :
    incidentEdges (tightGraph k nPair nHub) tightHub =
      Finset.univ.image (fun p : Fin k × Fin nHub ↦ (Sum.inr p : TightEdge k nPair nHub)) := by
  ext e
  rw [mem_incidentEdges, (tightGraph k nPair nHub).inc_iff, Finset.mem_image]
  cases e with
  | inl ij => simp [tightGraph]
  | inr ij => simp [tightGraph]

private theorem incidentEdges_tightRight (k nPair nHub : ℕ) (i : Fin k) :
    incidentEdges (tightGraph k nPair nHub) (tightRight i) =
      Finset.univ.image (fun j : Fin nPair ↦ (Sum.inl (i, j) : TightEdge k nPair nHub)) := by
  ext e
  rw [mem_incidentEdges, (tightGraph k nPair nHub).inc_iff, Finset.mem_image]
  cases e with
  | inl ij => rcases ij with ⟨i', j⟩; simp [tightGraph, eq_comm]
  | inr ij => simp [tightGraph]

private theorem incidentEdges_tightLeft (k nPair nHub : ℕ) (i : Fin k) :
    incidentEdges (tightGraph k nPair nHub) (tightLeft i) =
      (Finset.univ.image (fun j : Fin nPair ↦ (Sum.inl (i, j) : TightEdge k nPair nHub))) ∪
      (Finset.univ.image (fun j : Fin nHub ↦ (Sum.inr (i, j) : TightEdge k nPair nHub))) := by
  ext e
  rw [mem_incidentEdges, (tightGraph k nPair nHub).inc_iff, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  cases e with
  | inl ij => rcases ij with ⟨i', j⟩; simp [tightGraph, eq_comm]
  | inr ij => rcases ij with ⟨i', j⟩; simp [tightGraph, eq_comm]

/-- `tightArrival k nPair nHub` is duplicate-free. -/
theorem tightArrival_nodup (k nPair nHub : ℕ) : (tightArrival k nPair nHub).Nodup := by
  simp only [tightArrival, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_finRange nPair).map fun j₁ j₂ h ↦ by simpa using h, ?_⟩
    exact (List.nodup_finRange k).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ by
      intro e h₁ h₂
      simp only [List.mem_map] at h₁ h₂
      rcases h₁ with ⟨_, _, rfl⟩
      rcases h₂ with ⟨_, _, h⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact hne h.1.symm
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_finRange nHub).map fun j₁ j₂ h ↦ by simpa using h, ?_⟩
    exact (List.nodup_finRange k).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ by
      intro e h₁ h₂
      simp only [List.mem_map] at h₁ h₂
      rcases h₁ with ⟨_, _, rfl⟩
      rcases h₂ with ⟨_, _, h⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact hne h.1.symm
  · intro e₁ h₁ e₂ h₂
    simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
    rcases h₁ with ⟨_, _, _, _, rfl⟩
    rcases h₂ with ⟨_, _, _, _, rfl⟩
    simp

/-- `tightArrival k nPair nHub` contains every edge of `tightGraph k nPair nHub`. -/
theorem tightArrival_full (k nPair nHub : ℕ) (e : TightEdge k nPair nHub) :
    e ∈ tightArrival k nPair nHub := by
  simp only [tightArrival, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and]
  cases e with
  | inl ij => exact Or.inl ⟨ij.1, ij.2, rfl⟩
  | inr ij => exact Or.inr ⟨ij.1, ij.2, rfl⟩

private theorem phase1_state {k nPair nHub : ℕ} {κ : Type*} [Fintype κ]
    (wPair : Fin nPair → ℝ) (wHub : Fin nHub → ℝ) (cls : ℝ → κ)
    (ls : List (Fin k)) (hls : ls.Nodup) :
    let G := tightGraph k nPair nHub
    let w := tightWeight wPair wHub
    let Bp : ℕ := classBinSum wPair cls (List.finRange nPair)
    let st := (ls.flatMap fun i ↦ (List.finRange nPair).map fun j ↦ Sum.inl (i, j)).foldl
      (onlineStep G w cls) (OnlineState.empty _ _ κ)
    st.usedColors tightHub = ∅ ∧
      (∀ i : Fin k, st.usedColors (tightLeft i) = if i ∈ ls then Finset.range Bp else ∅) ∧
      (∀ i : Fin k, st.usedColors (tightRight i) = if i ∈ ls then Finset.range Bp else ∅) ∧
      (∀ i : Fin k, ∀ c : κ, st.openColor s(tightHub, tightLeft i) c = none) ∧
      (∀ i : Fin k, i ∉ ls → ∀ c : κ, st.openColor s(tightLeft i, tightRight i) c = none) := by
  classical
  induction ls using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  | append_singleton l i ih =>
    have hnd_l : l.Nodup := (List.nodup_append.1 hls).1
    have hi_not : i ∉ l := fun h ↦ (List.nodup_append.1 hls).2.2 i h i List.mem_cons_self rfl
    rcases ih hnd_l with ⟨hhub, hleft, hright, hopen_h, hopen_p⟩
    set G := tightGraph k nPair nHub
    set w := tightWeight wPair wHub
    set Bp : ℕ := classBinSum wPair cls (List.finRange nPair)
    set st₀ := (l.flatMap fun i' ↦ (List.finRange nPair).map fun j ↦ Sum.inl (i', j)).foldl
      (onlineStep G w cls) (OnlineState.empty _ _ κ)
    set es : List (TightEdge k nPair nHub) := (List.finRange nPair).map fun j ↦ Sum.inl (i, j)
    have hR : st₀.usedColors (tightLeft i) ∪ st₀.usedColors (tightRight i) = Finset.range 0 := by
      simp [hleft i, hright i, hi_not]
    have hnd_es : es.Nodup := (List.nodup_finRange nPair).map fun j₁ j₂ h ↦ by simpa using h
    have hends_es : ∀ e ∈ es, G.ends e = s(tightLeft i, tightRight i) := by
      intro e he
      simp only [es, List.mem_map] at he
      rcases he with ⟨j, _, rfl⟩
      rfl
    have hinv := run_pair_block (G := G) (w := w) (cls := cls) hR (hopen_p i hi_not) hnd_es hends_es
    have hN : classBinSum w cls es = Bp := classBinSum_map _ w cls (List.finRange nPair)
    have hfold :
        ((l ++ [i]).flatMap fun i' ↦ (List.finRange nPair).map fun j ↦ Sum.inl (i', j)).foldl
          (onlineStep G w cls) (OnlineState.empty _ _ κ) =
        es.foldl (onlineStep G w cls) st₀ := by
      simp [List.flatMap_append, List.foldl_append, st₀, es]
    dsimp only
    rw [hfold]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hinv.used_other tightHub (by simp) (by simp), hhub]
    · intro i'
      by_cases hii' : i' = i
      · subst i'
        rw [hinv.used_a, hN, hleft i]
        simp [hi_not]
      · rw [hinv.used_other (tightLeft i') (by simp [hii']) (by simp), hleft i']
        simp [hii']
    · intro i'
      by_cases hii' : i' = i
      · subst i'
        rw [hinv.used_b, hN, hright i]
        simp [hi_not]
      · rw [hinv.used_other (tightRight i') (by simp) (by simp [hii']), hright i']
        simp [hii']
    · intro i' c
      have hne : s(tightHub, tightLeft i') ≠ s(tightLeft i, tightRight i) := by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      rw [hinv.open_other _ c hne]
      exact hopen_h i' c
    · intro i' hi' c
      have hii' : i' ≠ i := fun h ↦ hi' (by simp [h])
      have hi'_l : i' ∉ l := fun h ↦ hi' (List.mem_append_left _ h)
      have hne : s(tightLeft i', tightRight i') ≠ s(tightLeft i, tightRight i) := by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hii' (by simpa using h1)
        · simp at h1
      rw [hinv.open_other _ c hne]
      exact hopen_p i' hi'_l c

private theorem phase2_state {k nPair nHub : ℕ} {κ : Type*} [Fintype κ]
    (wPair : Fin nPair → ℝ) (wHub : Fin nHub → ℝ) (cls : ℝ → κ)
    (ls : List (Fin k)) (hls : ls.Nodup) :
    let G := tightGraph k nPair nHub
    let w := tightWeight wPair wHub
    let Bp : ℕ := classBinSum wPair cls (List.finRange nPair)
    let Bh : ℕ := classBinSum wHub cls (List.finRange nHub)
    let st₁ := ((List.finRange k).flatMap fun i ↦
      (List.finRange nPair).map fun j ↦ Sum.inl (i, j)).foldl
      (onlineStep G w cls) (OnlineState.empty _ _ κ)
    let st := (ls.flatMap fun i ↦ (List.finRange nHub).map fun j ↦ Sum.inr (i, j)).foldl
      (onlineStep G w cls) st₁
    st.usedColors tightHub = Finset.Ico Bp (Bp + ls.length * Bh) ∧
      (∀ i : Fin k, i ∉ ls → st.usedColors (tightLeft i) = Finset.range Bp) ∧
      (∀ i : Fin k, i ∉ ls → ∀ c : κ, st.openColor s(tightHub, tightLeft i) c = none) ∧
      (0 < ls.length → 0 < Bh →
        ∃ e : TightEdge k nPair nHub, st.colorOf e = some (Bp + ls.length * Bh - 1)) := by
  classical
  rcases phase1_state (k := k) (nPair := nPair) (nHub := nHub) wPair wHub cls
    (List.finRange k) (List.nodup_finRange k) with ⟨hhub1, hleft1, _, hopen1, _⟩
  induction ls using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [hhub1], fun i _ ↦ by simpa using hleft1 i, fun i _ c ↦ hopen1 i c,
      fun h _ ↦ by simp at h⟩
  | append_singleton l i ih =>
    have hnd_l : l.Nodup := (List.nodup_append.1 hls).1
    have hi_not : i ∉ l := fun h ↦ (List.nodup_append.1 hls).2.2 i h i List.mem_cons_self rfl
    rcases ih hnd_l with ⟨hhub, hleft, hopen, _⟩
    set G := tightGraph k nPair nHub
    set w := tightWeight wPair wHub
    set Bp : ℕ := classBinSum wPair cls (List.finRange nPair)
    set Bh : ℕ := classBinSum wHub cls (List.finRange nHub)
    set st₁ := ((List.finRange k).flatMap fun i' ↦
      (List.finRange nPair).map fun j ↦ Sum.inl (i', j)).foldl
      (onlineStep G w cls) (OnlineState.empty _ _ κ)
    set st₀ := (l.flatMap fun i' ↦ (List.finRange nHub).map fun j ↦ Sum.inr (i', j)).foldl
      (onlineStep G w cls) st₁
    set es : List (TightEdge k nPair nHub) := (List.finRange nHub).map fun j ↦ Sum.inr (i, j)
    have hR : st₀.usedColors tightHub ∪ st₀.usedColors (tightLeft i) =
        Finset.range (Bp + l.length * Bh) := by
      rw [hhub, hleft i hi_not, Finset.union_comm]
      exact union_range_ico Bp (l.length * Bh)
    have hnd_es : es.Nodup := (List.nodup_finRange nHub).map fun j₁ j₂ h ↦ by simpa using h
    have hends_es : ∀ e ∈ es, G.ends e = s(tightHub, tightLeft i) := by
      intro e he
      simp only [es, List.mem_map] at he
      rcases he with ⟨j, _, rfl⟩
      rfl
    have hinv := run_pair_block (G := G) (w := w) (cls := cls) hR (hopen i hi_not) hnd_es hends_es
    have hN : classBinSum w cls es = Bh := classBinSum_map _ w cls (List.finRange nHub)
    have hfold :
        ((l ++ [i]).flatMap fun i' ↦ (List.finRange nHub).map fun j ↦ Sum.inr (i', j)).foldl
          (onlineStep G w cls) st₁ =
        es.foldl (onlineStep G w cls) st₀ := by
      simp [List.flatMap_append, List.foldl_append, st₀, es]
    have hlen : (l ++ [i]).length * Bh = l.length * Bh + Bh := by
      simp [Nat.add_mul]
    dsimp only
    rw [hfold]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hinv.used_a, hhub, hN, hlen]
      ext c
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    · intro i' hi'
      have hii' : i' ≠ i := fun h ↦ hi' (by simp [h])
      have hi'_l : i' ∉ l := fun h ↦ hi' (List.mem_append_left _ h)
      rw [hinv.used_other (tightLeft i') (by simp) (by simp [hii'])]
      exact hleft i' hi'_l
    · intro i' hi' c
      have hii' : i' ≠ i := fun h ↦ hi' (by simp [h])
      have hi'_l : i' ∉ l := fun h ↦ hi' (List.mem_append_left _ h)
      have hne : s(tightHub, tightLeft i') ≠ s(tightHub, tightLeft i) := by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hii' (by simpa using h2)
        · simp at h1
      rw [hinv.open_other _ c hne]
      exact hopen i' hi'_l c
    · intro _ hBh
      have hmem : Bp + (l ++ [i]).length * Bh - 1 ∈
          Finset.Ico (Bp + l.length * Bh) ((Bp + l.length * Bh) + classBinSum w cls es) := by
        rw [hN, hlen, Finset.mem_Ico]
        omega
      rcases hinv.color_range _ hmem with ⟨e, _, hcol⟩
      exact ⟨e, hcol⟩

/-- On `tightGraph k nPair nHub` under `tightArrival`, some edge receives color
`Bp + k * Bh - 1`. -/
theorem tightGraph_maxColor_achieved {k nPair nHub : ℕ} {κ : Type*} [Fintype κ]
    (hk : 1 ≤ k) (wPair : Fin nPair → ℝ) (wHub : Fin nHub → ℝ) (cls : ℝ → κ)
    (hBh : 0 < classBinSum wHub cls (List.finRange nHub)) :
    ∃ e : TightEdge k nPair nHub,
      onlineColoring (tightGraph k nPair nHub) (tightWeight wPair wHub) cls
        (tightArrival k nPair nHub) e =
      classBinSum wPair cls (List.finRange nPair) +
        k * classBinSum wHub cls (List.finRange nHub) - 1 := by
  classical
  have h2 := phase2_state (k := k) (nPair := nPair) (nHub := nHub) wPair wHub cls
    (List.finRange k) (List.nodup_finRange k)
  rcases h2.2.2.2 (by simp; omega) hBh with ⟨e, he⟩
  refine ⟨e, ?_⟩
  have hrun :
      onlineRun (tightGraph k nPair nHub) (tightWeight wPair wHub) cls (tightArrival k nPair nHub) =
      ((List.finRange k).flatMap fun i ↦ (List.finRange nHub).map fun j ↦ Sum.inr (i, j)).foldl
        (onlineStep (tightGraph k nPair nHub) (tightWeight wPair wHub) cls)
        (((List.finRange k).flatMap fun i ↦ (List.finRange nPair).map fun j ↦ Sum.inl (i, j)).foldl
          (onlineStep (tightGraph k nPair nHub) (tightWeight wPair wHub) cls)
          (OnlineState.empty _ _ κ)) := by
    rw [tightArrival, onlineRun_append]
    congr 1
    simpa [onlineRun_nil] using onlineRun_append (tightGraph k nPair nHub)
      (tightWeight wPair wHub) cls []
      ((List.finRange k).flatMap fun i ↦ (List.finRange nPair).map fun j ↦ Sum.inl (i, j))
  exact onlineColoring_of_colorOf_eq_some (by rw [hrun]; simpa using he)

/-! ### `List.finRange` to `List.range` bridge and elementary `1 / k → 0` limit -/

/-- Mapping a function of `Fin.val` over `List.finRange n` equals mapping over `List.range n`. -/
theorem finRange_map_eq_range {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun j : Fin n ↦ f j.1) = (List.range n).map f := by
  have h := List.map_map (f := Fin.val) (g := f) (l := List.finRange n)
  simpa [Function.comp_def] using h.symm

/-- Filtering and mapping functions of `Fin.val` over `List.finRange n` reduces to
`List.range n`. -/
theorem finRange_filter_map_eq_range {α : Type*} (n : ℕ) (p : ℕ → Bool) (f : ℕ → α) :
    ((List.finRange n).filter (fun j : Fin n ↦ p j.1)).map (fun j : Fin n ↦ f j.1) =
      ((List.range n).filter p).map f := by
  have hmap : ((List.finRange n).map Fin.val).filter p =
      ((List.finRange n).filter (p ∘ Fin.val)).map Fin.val := List.filter_map
  calc
    ((List.finRange n).filter (fun j : Fin n ↦ p j.1)).map (fun j : Fin n ↦ f j.1)
      = (((List.finRange n).filter (p ∘ Fin.val)).map Fin.val).map f := by
          rw [List.map_map]; rfl
    _ = (((List.finRange n).map Fin.val).filter p).map f := by rw [← hmap]
    _ = ((List.range n).filter p).map f := by simp

/-- Mapping an alternating even/odd profile over `List.range (2 * n)` gives `nfAlt x y n`. -/
theorem range_two_mul_map_alt (x y : ℝ) (n : ℕ) :
    (List.range (2 * n)).map (fun j ↦ if j % 2 = 0 then x else y) = nfAlt x y n := by
  induction n with
  | zero => simp [nfAlt]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton, ih]
    simp [nfAlt, List.append_assoc]

/-- Elementary limit `1 / k → 0` as `k → ∞`. -/
theorem tendsto_one_div_nat_zero :
    Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 (le_trans (le_max_right N 1) hk)
  have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (le_trans (le_max_left N 1) hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hkpos]
  have h1 : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).1 hN |> fun h ↦ by linarith
  nlinarith


/-- Vertex bin bound on `tightGraph` from blockwise packing bounds `mPair` and `mHub`. -/
theorem tightGraph_hasVertexBinBound {k nPair nHub mPair mHub m : ℕ}
    {wPair : Fin nPair → ℝ} {wHub : Fin nHub → ℝ}
    (hp : CanPackInBins (Finset.univ : Finset (Fin nPair)) wPair mPair)
    (hh : CanPackInBins (Finset.univ : Finset (Fin nHub)) wHub mHub)
    (hsum : mPair + mHub ≤ m) (hkm : k * mHub ≤ m) :
    HasVertexBinBound (tightGraph k nPair nHub) (tightWeight wPair wHub) m := by
  refine HasVertexBinBound.of_forall fun v ↦ ?_
  cases v with
  | none =>
    rw [incidentEdges_tightHub]
    exact (canPackInBins_prod_univ (fun _ _ h ↦ Sum.inr.inj h) fun _ ↦ hh).mono_bins hkm
  | some p =>
    rcases p with ⟨i, isRight⟩
    cases isRight with
    | false =>
      rw [incidentEdges_tightLeft]
      have hdisj : Disjoint
          (Finset.univ.image (fun j : Fin nPair ↦ (Sum.inl (i, j) : TightEdge k nPair nHub)))
          (Finset.univ.image (fun j : Fin nHub ↦ (Sum.inr (i, j) : TightEdge k nPair nHub))) := by
        rw [Finset.disjoint_left]
        intro e h₁ h₂
        rcases Finset.mem_image.1 h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 h₂ with ⟨_, _, h⟩
        simp at h
      have hp' := canPackInBins_image_of_inj
        (g := fun j : Fin nPair ↦ (Sum.inl (i, j) : TightEdge k nPair nHub))
        (w := tightWeight wPair wHub) (fun _ _ h ↦ by simpa using h) hp
      have hh' := canPackInBins_image_of_inj
        (g := fun j : Fin nHub ↦ (Sum.inr (i, j) : TightEdge k nPair nHub))
        (w := tightWeight wPair wHub) (fun _ _ h ↦ by simpa using h) hh
      exact (canPackInBins_union_disjoint hdisj hp' hh').mono_bins hsum
    | true =>
      rw [incidentEdges_tightRight]
      have hp' := canPackInBins_image_of_inj
        (g := fun j : Fin nPair ↦ (Sum.inl (i, j) : TightEdge k nPair nHub))
        (w := tightWeight wPair wHub) (fun _ _ h ↦ by simpa using h) hp
      exact hp'.mono_bins (by omega)

end Papers.arxiv_2012_15056
