module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "On $k$-rainbow domination in
   middle graphs", arXiv:2011.08635 (v1), https://arxiv.org/abs/2011.08635v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2011_08635.Defs

import Papers.arxiv_2011_08635.CliqueBounds
import Papers.arxiv_2011_08635.GeneralBounds
import Papers.arxiv_2011_08635.PathBounds
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Middle 3-Rainbow Domination Number of Cycles (`arXiv:2011.08635v1`, Section 3, `prop:cycle`)

Exact determination of $\gamma_{r3}^\star(C_n)$ on canonical cycle graphs
`SimpleGraph.cycleGraph n` for all $n \ge 3$ (Proposition `prop:cycle` of Kijung Kim, *"On
$k$-rainbow domination in middle graphs"*, `arXiv:2011.08635v1`), together with the canonical
bijection between `Fin n` and `(cycleGraph n).edgeSet`.

## Main declarations

- `Papers.arxiv_2011_08635.cycleEdge`, `mem_cycleEdge_iff`, `cycleEdge_inj`, `cycleEdge_surj`,
  `cycleEdgeEquiv`, `sum_cycleGraph_edgeSet`: canonical parameterization of
  `(cycleGraph n).edgeSet` for $n \ge 3$.
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_cycleGraph`: Proposition `prop:cycle`
  evaluating $\gamma_{r3}^\star(C_n)$ modulo $3$ for all $n \ge 3$.

## Proof notes

For $n = 3$, $C_3 = K_3$ (`SimpleGraph.cycleGraph_three_eq_top`) reduces directly to
`middleRainbowDomNumber_top_fin_three`. For $n \ge 4$, upper bounds follow from adding the closing
edge to $P_n$ via `middleRainbowDomNumber_sup_edge_bounds` when $n \equiv 1 \pmod 3$, and from
explicit periodic colorings when $n \equiv 0, 2 \pmod 3$ (indexing the periodic blocks over
$0 \le j < n - 2$ when $n \equiv 2 \pmod 3$). For the lower bound, a unified cycle-cutting lemma
$C_n \to P_{n - m}$ ($m \in \{1, 2\}$) combined with cyclic rotation, double counting of
$2 |f(v_k)| + |f(e_{k-1})| + |f(e_k)|$, and the 7-vertex window reconfiguration for $n \ge 7$
establishes the sharp bound across all three residue classes.

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 3, Proposition
  `prop:cycle` (lines 504–768).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

/-! ### 1. Canonical Edge Parameterization of `cycleGraph n` -/

section CycleEdges

private theorem fin_val_add_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i : Fin n) :
    (i + 1).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  have h1 : (1 : Fin n).1 = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self]

private theorem fin_val_sub_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i : Fin n) :
    (i - 1).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  let j : Fin n := ⟨if i.1 = 0 then n - 1 else i.1 - 1, by split_ifs <;> omega⟩
  have hj : j + 1 = i := by
    apply Fin.ext
    rw [fin_val_add_one hn j]
    dsimp only [j]
    split_ifs <;> omega
  have heq : i - 1 = j := by rw [← hj, add_sub_cancel_right]
  exact congrArg Fin.val heq

private theorem mkFin_add_one {n a b : ℕ} [NeZero n] (ha : a < n) (hb : b < n)
    (hab : a + 1 = b) :
    (⟨a, ha⟩ : Fin n) + 1 = ⟨b, hb⟩ := by
  apply Fin.ext
  rw [fin_val_add_one (by omega)]
  dsimp only
  split_ifs <;> omega

private theorem mkFin_sub_one {n a b : ℕ} [NeZero n] (ha : a < n) (hb : b < n)
    (hab : b + 1 = a) :
    (⟨a, ha⟩ : Fin n) - 1 = ⟨b, hb⟩ := by
  rw [← mkFin_add_one hb ha hab, add_sub_cancel_right]

/-- Canonical consecutive edge `{i, i + 1}` in `cycleGraph n` for `3 ≤ n` and `i : Fin n`. -/
def cycleEdge (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).edgeSet :=
  let _ : NeZero n := ⟨by omega⟩
  ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩

/-- Underlying `Sym2 (Fin n)` pair of `cycleEdge n hn i`. -/
theorem cycleEdge_coe {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    (cycleEdge n hn i : Sym2 (Fin n)) = s(i, i + 1) := by
  rw [cycleEdge]

/-- Incidence characterization for `cycleEdge n hn i`. -/
@[simp]
theorem mem_cycleEdge_iff {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i v : Fin n) :
    v ∈ (cycleEdge n hn i : Sym2 (Fin n)) ↔ v = i ∨ v = i + 1 := by
  rw [cycleEdge_coe, Sym2.mem_iff]

/-- Distinct vertices index distinct consecutive edges in `cycleGraph n` when `3 ≤ n`. -/
theorem cycleEdge_inj {n : ℕ} (hn : 3 ≤ n) {i₁ i₂ : Fin n}
    (heq : cycleEdge n hn i₁ = cycleEdge n hn i₂) : i₁ = i₂ := by
  have _ : NeZero n := ⟨by omega⟩
  have hval : s(i₁, i₁ + 1) = s(i₂, i₂ + 1) := congrArg Subtype.val heq
  rw [Sym2.eq_iff] at hval
  rcases hval with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have hv1 : i₁.1 = (i₂ + 1).1 := congrArg Fin.val h1
    have hv2 : (i₁ + 1).1 = i₂.1 := congrArg Fin.val h2
    rw [fin_val_add_one (by omega)] at hv1 hv2
    split_ifs at hv1 hv2 <;> omega

/-- Every edge of `cycleGraph n` (`3 ≤ n`) has the form `cycleEdge n hn i` for some
`i : Fin n`. -/
theorem cycleEdge_surj {n : ℕ} (hn : 3 ≤ n) (e : (cycleGraph n).edgeSet) :
    ∃ i : Fin n, e = cycleEdge n hn i := by
  have _ : NeZero n := ⟨by omega⟩
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at hs
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hs with rfl | rfl
  · exact ⟨u, rfl⟩
  · exact ⟨v, Subtype.ext Sym2.eq_swap⟩

/-- Canonical equivalence `Fin n ≃ (cycleGraph n).edgeSet` for `3 ≤ n`. -/
noncomputable def cycleEdgeEquiv (n : ℕ) (hn : 3 ≤ n) : Fin n ≃ (cycleGraph n).edgeSet :=
  Equiv.ofBijective (cycleEdge n hn)
    ⟨fun _ _ h ↦ cycleEdge_inj hn h, fun e ↦ ⟨(cycleEdge_surj hn e).choose,
      (cycleEdge_surj hn e).choose_spec.symm⟩⟩

@[simp]
theorem cycleEdgeEquiv_apply {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycleEdgeEquiv n hn i = cycleEdge n hn i := by
  rw [cycleEdgeEquiv]
  rfl

@[simp]
theorem cycleEdgeEquiv_symm_cycleEdge {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleEdgeEquiv n hn).symm (cycleEdge n hn i) = i :=
  (cycleEdgeEquiv n hn).symm_apply_apply i

/-- Reindex a sum over `(cycleGraph n).edgeSet` along `Fin n` when `3 ≤ n`. -/
theorem sum_cycleGraph_edgeSet {n : ℕ} (hn : 3 ≤ n) [Fintype (cycleGraph n).edgeSet]
    {M : Type*} [AddCommMonoid M] (φ : (cycleGraph n).edgeSet → M) :
    ∑ e : (cycleGraph n).edgeSet, φ e = ∑ i : Fin n, φ (cycleEdge n hn i) :=
  (Fintype.sum_equiv (cycleEdgeEquiv n hn)
    (fun i ↦ φ (cycleEdge n hn i)) φ fun _ ↦ by simp).symm

end CycleEdges

/-! ### 2. Upper-Bound Constructions on `cycleGraph n` -/

section UpperBounds

private def cycleTarget (n : ℕ) : ℕ :=
  if n % 3 = 1 then (4 * n + 2) / 3
  else if n % 3 = 2 then (4 * n + 1) / 3
  else (4 * n) / 3

private theorem pathGraph_sup_closingEdge_eq_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    pathGraph n ⊔ fromEdgeSet {s((⟨0, by omega⟩ : Fin n), ⟨n - 1, by omega⟩)} = cycleGraph n := by
  have _ : NeZero n := ⟨by omega⟩
  let u₀ : Fin n := ⟨0, by omega⟩
  let uₙ : Fin n := ⟨n - 1, by omega⟩
  have huₙ_succ : uₙ + 1 = u₀ := by
    apply Fin.ext; rw [fin_val_add_one (by omega)]; dsimp only [uₙ, u₀]; split_ifs <;> omega
  ext a b
  simp only [sup_adj, pathGraph_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro ((hab | hba) | ⟨hs, _⟩)
    · have hb : b = a + 1 := Fin.ext (by rw [fin_val_add_one (by omega)]; split_ifs <;> omega)
      exact hb ▸ TauCeti.cycleGraph_adj_add_one hn a
    · have ha : a = b + 1 := Fin.ext (by rw [fin_val_add_one (by omega)]; split_ifs <;> omega)
      exact ha ▸ (TauCeti.cycleGraph_adj_add_one hn b).symm
    · rw [Sym2.eq_iff] at hs
      have hadj : (cycleGraph n).Adj uₙ u₀ := huₙ_succ ▸ TauCeti.cycleGraph_adj_add_one hn uₙ
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj.symm
      · exact hadj
  · intro hab
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
    · have hval := fin_val_add_one (n := n) (by omega) a
      by_cases hlt : a.1 + 1 < n
      · simp only [hlt, ↓reduceIte] at hval
        exact Or.inl (Or.inl hval.symm)
      · simp only [hlt, ↓reduceIte] at hval
        have ha : a = uₙ := Fin.ext (by dsimp only [uₙ]; omega)
        have hb : a + 1 = u₀ := Fin.ext hval
        refine Or.inr ⟨?_, fun h ↦ (cycleGraph n).ne_of_adj hab h⟩
        rw [hb, ha, Sym2.eq_swap]
    · have hval := fin_val_add_one (n := n) (by omega) b
      by_cases hlt : b.1 + 1 < n
      · simp only [hlt, ↓reduceIte] at hval
        exact Or.inl (Or.inr hval.symm)
      · simp only [hlt, ↓reduceIte] at hval
        have hb : b = uₙ := Fin.ext (by dsimp only [uₙ]; omega)
        have ha : b + 1 = u₀ := Fin.ext hval
        refine Or.inr ⟨?_, fun h ↦ (cycleGraph n).ne_of_adj hab h⟩
        rw [ha, hb]

private theorem middleRainbowDomNumber_cycleGraph_le_pathGraph_add_one {n : ℕ} (hn : 3 ≤ n)
    [Fintype (cycleGraph n).edgeSet] [Fintype (pathGraph n).edgeSet] :
    middleRainbowDomNumber (cycleGraph n) 3 ≤
      middleRainbowDomNumber (pathGraph n) 3 + 1 := by
  classical
  let u₀ : Fin n := ⟨0, by omega⟩
  let uₙ : Fin n := ⟨n - 1, by omega⟩
  have hne : u₀ ≠ uₙ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, uₙ] at this; omega
  have hnadj : ¬ (pathGraph n).Adj u₀ uₙ := by rw [pathGraph_adj]; dsimp [u₀, uₙ]; omega
  let iso : (pathGraph n ⊔ fromEdgeSet {s(u₀, uₙ)}) ≃g cycleGraph n :=
    pathGraph_sup_closingEdge_eq_cycleGraph hn ▸ SimpleGraph.Iso.refl
  have hle := (middleRainbowDomNumber_sup_edge_bounds (pathGraph n) hne hnadj 3).2
  rwa [Iso.middleRainbowDomNumber_eq iso 3] at hle

private noncomputable def cycleUpperModZero (n : ℕ) (hn : 3 ≤ n) :
    Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)
  | Sum.inl v => if v.1 % 3 = 0 then {0} else ∅
  | Sum.inr e => if ((cycleEdgeEquiv n hn).symm e).1 % 3 = 1 then Finset.univ else ∅

private theorem isMiddleRainbowDomFun_cycleUpperModZero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    IsMiddleRainbowDomFun (cycleGraph n) 3 (cycleUpperModZero n hn) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
  · dsimp only [cycleUpperModZero] at hv
    have hv0 : v.1 % 3 ≠ 0 := fun h ↦ by simp [h] at hv
    rcases (show v.1 % 3 = 1 ∨ v.1 % 3 = 2 by omega) with h1 | h2
    · exact ⟨cycleEdge n hn v, by simp, by simp [cycleUpperModZero, h1]⟩
    · have hsub : (v - 1).1 = v.1 - 1 := by rw [fin_val_sub_one (by omega)]; split_ifs <;> omega
      refine ⟨cycleEdge n hn (v - 1), ?_, ?_⟩
      · rw [mem_cycleEdge_iff, sub_add_cancel]; exact Or.inr rfl
      · simp [cycleUpperModZero, show (v - 1).1 % 3 = 1 by omega]
  · obtain ⟨i, rfl⟩ := cycleEdge_surj hn e
    simp only [cycleUpperModZero, cycleEdgeEquiv_symm_cycleEdge] at he
    have hi1 : i.1 % 3 ≠ 1 := fun h ↦ by
      simp only [h, ↓reduceIte] at he; exact Finset.univ_nonempty.ne_empty he
    rcases (show i.1 % 3 = 0 ∨ i.1 % 3 = 2 by omega) with hi0 | hi2
    · have hs : (i + 1).1 = i.1 + 1 := by rw [fin_val_add_one (by omega)]; split_ifs <;> omega
      have hne : cycleEdge n hn (i + 1) ≠ cycleEdge n hn i := fun h ↦ by
        have := congrArg Fin.val (cycleEdge_inj hn h); omega
      refine Or.inr ⟨cycleEdge n hn (i + 1), hne, ⟨i + 1, by simp, by simp⟩, ?_⟩
      simp [cycleUpperModZero, show (i + 1).1 % 3 = 1 by omega]
    · have hs : (i - 1).1 = i.1 - 1 := by rw [fin_val_sub_one (by omega)]; split_ifs <;> omega
      have hne : cycleEdge n hn (i - 1) ≠ cycleEdge n hn i := fun h ↦ by
        have := congrArg Fin.val (cycleEdge_inj hn h); omega
      refine Or.inr ⟨cycleEdge n hn (i - 1), hne, ⟨i, by simp, ?_⟩, ?_⟩
      · rw [mem_cycleEdge_iff, sub_add_cancel]; exact Or.inr rfl
      · simp [cycleUpperModZero, show (i - 1).1 % 3 = 1 by omega]

private theorem sum_range_ite_mod_three_zero (m : ℕ) :
    (∑ i ∈ Finset.range m, if i % 3 = 0 then 1 else 0) = (m + 2) / 3 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

private theorem sum_range_ite_mod_three_one (m : ℕ) :
    (∑ i ∈ Finset.range m, if i % 3 = 1 then 3 else 0) = 3 * ((m + 1) / 3) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

private theorem middleRainbowDomWeight_cycleUpperModZero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0)
    [Fintype (cycleGraph n).edgeSet] :
    middleRainbowDomWeight (cycleUpperModZero n hn) = (4 * n) / 3 := by
  rw [middleRainbowDomWeight_eq_add, sum_cycleGraph_edgeSet hn]
  have hv : ∑ v : Fin n, (cycleUpperModZero n hn (Sum.inl v)).card = (n + 2) / 3 := by
    rw [← sum_range_ite_mod_three_zero n, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [cycleUpperModZero]; split_ifs <;> simp
  have he : ∑ i : Fin n, (cycleUpperModZero n hn (Sum.inr (cycleEdge n hn i))).card =
      3 * ((n + 1) / 3) := by
    rw [← sum_range_ite_mod_three_one n, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cycleUpperModZero, cycleEdgeEquiv_symm_cycleEdge]; split_ifs <;> simp
  rw [hv, he]; omega

private noncomputable def cycleUpperModTwo (n : ℕ) (hn : 3 ≤ n) :
    Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)
  | Sum.inl v => if v.1 < n - 2 ∧ v.1 % 3 = 0 then {0} else ∅
  | Sum.inr e =>
      let i := (cycleEdgeEquiv n hn).symm e
      if (i.1 < n - 2 ∧ i.1 % 3 = 1) ∨ i.1 = n - 2 then Finset.univ else ∅

private theorem isMiddleRainbowDomFun_cycleUpperModTwo {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2) :
    IsMiddleRainbowDomFun (cycleGraph n) 3 (cycleUpperModTwo n (by omega)) := by
  have hn3 : 3 ≤ n := by omega
  have _ : NeZero n := ⟨by omega⟩
  let i₀ : Fin n := ⟨n - 2, by omega⟩
  have hi₀_succ : i₀ + 1 = ⟨n - 1, by omega⟩ := mkFin_add_one _ _ (by omega)
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
  · dsimp only [cycleUpperModTwo] at hv
    by_cases hv_lt : v.1 < n - 2
    · have hv0 : v.1 % 3 ≠ 0 := fun h0 ↦ by simp [hv_lt, h0] at hv
      rcases (show v.1 % 3 = 1 ∨ v.1 % 3 = 2 by omega) with h1 | h2
      · exact ⟨cycleEdge n hn3 v, by simp, by simp [cycleUpperModTwo, hv_lt, h1]⟩
      · have hs : (v - 1).1 = v.1 - 1 := by rw [fin_val_sub_one (by omega)]; split_ifs <;> omega
        refine ⟨cycleEdge n hn3 (v - 1), ?_, ?_⟩
        · rw [mem_cycleEdge_iff, sub_add_cancel]; exact Or.inr rfl
        · simp [cycleUpperModTwo, show (v - 1).1 < n - 2 by omega,
            show (v - 1).1 % 3 = 1 by omega]
    · have hv_mem : v = i₀ ∨ v = i₀ + 1 := by
        rcases (show v.1 = n - 2 ∨ v.1 = n - 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · rw [hi₀_succ]; exact Or.inr (Fin.ext h)
      exact ⟨cycleEdge n hn3 i₀, (mem_cycleEdge_iff hn3 i₀ v).mpr hv_mem,
        by simp [cycleUpperModTwo, i₀]⟩
  · obtain ⟨i, rfl⟩ := cycleEdge_surj hn3 e
    simp only [cycleUpperModTwo, cycleEdgeEquiv_symm_cycleEdge] at he
    have hnot : ¬ ((i.1 < n - 2 ∧ i.1 % 3 = 1) ∨ i.1 = n - 2) := fun h ↦ by
      simp only [h, ↓reduceIte] at he; exact Finset.univ_nonempty.ne_empty he
    by_cases hi_lt : i.1 < n - 2
    · have hi1 : i.1 % 3 ≠ 1 := fun h1 ↦ hnot (Or.inl ⟨hi_lt, h1⟩)
      rcases (show i.1 % 3 = 0 ∨ i.1 % 3 = 2 by omega) with hi0 | hi2
      · have hs : (i + 1).1 = i.1 + 1 := by rw [fin_val_add_one (by omega)]; split_ifs <;> omega
        have hne : cycleEdge n hn3 (i + 1) ≠ cycleEdge n hn3 i := fun h ↦ by
          have := congrArg Fin.val (cycleEdge_inj hn3 h); omega
        refine Or.inr ⟨cycleEdge n hn3 (i + 1), hne, ⟨i + 1, by simp, by simp⟩, ?_⟩
        simp [cycleUpperModTwo, show (i + 1).1 < n - 2 by omega, show (i + 1).1 % 3 = 1 by omega]
      · have hs : (i - 1).1 = i.1 - 1 := by rw [fin_val_sub_one (by omega)]; split_ifs <;> omega
        have hne : cycleEdge n hn3 (i - 1) ≠ cycleEdge n hn3 i := fun h ↦ by
          have := congrArg Fin.val (cycleEdge_inj hn3 h); omega
        refine Or.inr ⟨cycleEdge n hn3 (i - 1), hne, ⟨i, by simp, ?_⟩, ?_⟩
        · rw [mem_cycleEdge_iff, sub_add_cancel]; exact Or.inr rfl
        · simp [cycleUpperModTwo, show (i - 1).1 < n - 2 by omega,
            show (i - 1).1 % 3 = 1 by omega]
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
      rw [hi_eq]
      have hne : cycleEdge n hn3 i₀ ≠ cycleEdge n hn3 ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp [i₀] at this; omega
      refine Or.inr ⟨cycleEdge n hn3 i₀, hne, ⟨⟨n - 1, by omega⟩, by simp, ?_⟩, ?_⟩
      · rw [mem_cycleEdge_iff, hi₀_succ]; exact Or.inr rfl
      · simp [cycleUpperModTwo, i₀]

private theorem middleRainbowDomWeight_cycleUpperModTwo {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2)
    [Fintype (cycleGraph n).edgeSet] :
    middleRainbowDomWeight (cycleUpperModTwo n (by omega)) = (4 * n + 1) / 3 := by
  have hn3 : 3 ≤ n := by omega
  rw [middleRainbowDomWeight_eq_add, sum_cycleGraph_edgeSet hn3]
  have hsplit : Finset.range n = Finset.range (n - 2 + 2) := congrArg Finset.range (by omega)
  have hv : ∑ v : Fin n, (cycleUpperModTwo n hn3 (Sum.inl v)).card = (n - 2 + 2) / 3 := by
    rw [← sum_range_ite_mod_three_zero (n - 2)]
    calc
      ∑ v : Fin n, (cycleUpperModTwo n hn3 (Sum.inl v)).card
          = ∑ i ∈ Finset.range n, (if i < n - 2 ∧ i % 3 = 0 then 1 else 0) := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              dsimp only [cycleUpperModTwo]; split_ifs <;> simp
      _ = ∑ i ∈ Finset.range (n - 2), (if i % 3 = 0 then 1 else 0) := by
            rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
            have hrest : ∑ i ∈ Finset.range (n - 2), (if i < n - 2 ∧ i % 3 = 0 then 1 else 0) =
                ∑ i ∈ Finset.range (n - 2), (if i % 3 = 0 then 1 else 0) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; simp [hi]
            rw [hrest]
            split_ifs <;> omega
  have he : ∑ i : Fin n, (cycleUpperModTwo n hn3 (Sum.inr (cycleEdge n hn3 i))).card =
      3 * ((n - 2 + 1) / 3) + 3 := by
    rw [← sum_range_ite_mod_three_one (n - 2)]
    calc
      ∑ i : Fin n, (cycleUpperModTwo n hn3 (Sum.inr (cycleEdge n hn3 i))).card
          = ∑ i ∈ Finset.range n,
              (if (i < n - 2 ∧ i % 3 = 1) ∨ i = n - 2 then 3 else 0) := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [cycleUpperModTwo, cycleEdgeEquiv_symm_cycleEdge]; split_ifs <;> simp
      _ = (∑ i ∈ Finset.range (n - 2), (if i % 3 = 1 then 3 else 0)) + 3 := by
            rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
            have hrest : ∑ i ∈ Finset.range (n - 2),
                  (if (i < n - 2 ∧ i % 3 = 1) ∨ i = n - 2 then 3 else 0) =
                ∑ i ∈ Finset.range (n - 2), (if i % 3 = 1 then 3 else 0) :=
              Finset.sum_congr rfl fun i hi ↦ by
                rw [Finset.mem_range] at hi; simp [hi, show i ≠ n - 2 by omega]
            rw [hrest]
            split_ifs <;> omega
  rw [hv, he]; omega

private theorem middleRainbowDomNumber_cycleGraph_le {n : ℕ} (hn : 4 ≤ n)
    [Fintype (cycleGraph n).edgeSet] :
    middleRainbowDomNumber (cycleGraph n) 3 ≤ cycleTarget n := by
  dsimp only [cycleTarget]
  by_cases h1 : n % 3 = 1
  · simp only [h1, ↓reduceIte]
    classical
    have hle := middleRainbowDomNumber_cycleGraph_le_pathGraph_add_one (by omega : 3 ≤ n)
    have hpath := middleRainbowDomNumber_pathGraph (n := n) (by omega)
    simp only [h1, ↓reduceIte] at hpath
    omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n % 3 = 2
    · simp only [h2, ↓reduceIte]
      exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun
        (isMiddleRainbowDomFun_cycleUpperModTwo (by omega) h2)).trans_eq
          (middleRainbowDomWeight_cycleUpperModTwo (by omega) h2)
    · simp only [h2, ↓reduceIte]
      have h0 : n % 3 = 0 := by omega
      exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun
        (isMiddleRainbowDomFun_cycleUpperModZero (by omega) h0)).trans_eq
          (middleRainbowDomWeight_cycleUpperModZero (by omega) h0)

end UpperBounds

/-! ### 3. Cyclic Rotation, Cycle-Cutting Reductions, and Lower Bound -/

section LowerBounds

/-- Cyclic shift automorphism `u ↦ u - k` of `cycleGraph n` (whose inverse shifts by `+ k`). -/
private def cycleRotIso {n : ℕ} [NeZero n] (k : Fin n) :
    cycleGraph n ≃g cycleGraph n where
  toFun u := u - k
  invFun u := u + k
  left_inv u := sub_add_cancel u k
  right_inv u := add_sub_cancel_right u k
  map_rel_iff' {u v} := by simp only [Equiv.coe_fn_mk, cycleGraph_adj', sub_sub_sub_cancel_right]

private def rotCycleFun {n : ℕ} [NeZero n] (k : Fin n)
    (f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)) :
    Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3) :=
  f ∘ (cycleRotIso k).middleGraph.symm

@[simp]
private theorem rotCycleFun_inl {n : ℕ} [NeZero n] (k : Fin n)
    (f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)) (i : Fin n) :
    rotCycleFun k f (Sum.inl i) = f (Sum.inl (i + k)) := by
  change f ((cycleRotIso k).middleGraph.symm (Sum.inl i)) = _
  rw [Iso.middleGraph_symm_apply_inl]
  rfl

@[simp]
private theorem rotCycleFun_inr_cycleEdge {n : ℕ} (hn : 3 ≤ n) [NeZero n] (k : Fin n)
    (f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)) (i : Fin n) :
    rotCycleFun k f (Sum.inr (cycleEdge n hn i)) = f (Sum.inr (cycleEdge n hn (i + k))) := by
  change f ((cycleRotIso k).middleGraph.symm (Sum.inr (cycleEdge n hn i))) = _
  rw [Iso.middleGraph_symm_apply_inr]
  congr 2
  apply Subtype.ext
  change s(i + k, i + 1 + k) = s(i + k, i + k + 1)
  rw [add_right_comm i 1 k]

private theorem isMiddleRainbowDomFun_rotCycleFun {n : ℕ} [NeZero n] (k : Fin n)
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) :
    IsMiddleRainbowDomFun (cycleGraph n) 3 (rotCycleFun k f) :=
  (Iso.isMiddleRainbowDomFun_iff (cycleRotIso k) 3 f).mpr hf

private theorem middleRainbowDomWeight_rotCycleFun {n : ℕ} [NeZero n]
    [Fintype (cycleGraph n).edgeSet] (k : Fin n)
    (f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)) :
    middleRainbowDomWeight (rotCycleFun k f) = middleRainbowDomWeight f := by
  rw [middleRainbowDomWeight_def, middleRainbowDomWeight_def]
  exact Fintype.sum_equiv (cycleRotIso k).middleGraph.symm
    (fun x ↦ (f ((cycleRotIso k).middleGraph.symm x)).card) (fun y ↦ (f y).card) fun _ ↦ rfl

private def shiftCycleEdge {n m : ℕ} (hn : 3 ≤ n) (hm : m + 2 ≤ n)
    (e : (pathGraph (n - m)).edgeSet) : (cycleGraph n).edgeSet :=
  ⟨Sym2.map (fun u : Fin (n - m) ↦ (⟨u.1 + m, by omega⟩ : Fin n)) e.1, by
    have _ : NeZero n := ⟨by omega⟩
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, pathGraph_adj] at hs
    change (cycleGraph n).Adj ⟨u.1 + m, _⟩ ⟨v.1 + m, _⟩
    rcases hs with huv | hvu
    · have hs' : (⟨u.1 + m, by omega⟩ : Fin n) + 1 = ⟨v.1 + m, by omega⟩ :=
        mkFin_add_one _ _ (by omega)
      exact hs' ▸ TauCeti.cycleGraph_adj_add_one hn _
    · have hs' : (⟨v.1 + m, by omega⟩ : Fin n) + 1 = ⟨u.1 + m, by omega⟩ :=
        mkFin_add_one _ _ (by omega)
      exact hs' ▸ (TauCeti.cycleGraph_adj_add_one hn _).symm⟩

private theorem shiftCycleEdge_pathEdge {n m j : ℕ} (hn : 3 ≤ n) (hm : m + 2 ≤ n)
    (hj : j + 1 < n - m) :
    shiftCycleEdge hn hm (pathEdge (n - m) j hj) = cycleEdge n hn ⟨j + m, by omega⟩ := by
  have _ : NeZero n := ⟨by omega⟩
  apply Subtype.ext
  dsimp only [shiftCycleEdge]
  rw [pathEdge_coe, cycleEdge_coe, mkFin_add_one _ (show j + m + 1 < n by omega) rfl]
  change s((⟨j + m, by omega⟩ : Fin n), ⟨(j + 1) + m, by omega⟩) =
    s(⟨j + m, by omega⟩, ⟨j + m + 1, by omega⟩)
  rw [Sym2.eq_iff]
  exact Or.inl ⟨rfl, Fin.ext (by dsimp only; omega)⟩

private def cutCycleFun {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 2 ≤ n)
    (f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)) :
    Fin (n - m) ⊕ (pathGraph (n - m)).edgeSet → Finset (Fin 3)
  | Sum.inl v =>
      f (Sum.inl ⟨v.1 + m, by omega⟩) ∪
        (if v.1 = 0 then f (Sum.inr (cycleEdge n (by omega) ⟨m - 1, by omega⟩)) else ∅) ∪
        (if v.1 = n - m - 1 then f (Sum.inr (cycleEdge n (by omega) ⟨n - 1, by omega⟩)) else ∅)
  | Sum.inr e => f (Sum.inr (shiftCycleEdge (by omega) hmn e))

private theorem isMiddleRainbowDomFun_cutCycleFun {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 2 ≤ n)
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) :
    IsMiddleRainbowDomFun (pathGraph (n - m)) 3 (cutCycleFun hm1 hmn f) := by
  have hn : 3 ≤ n := by omega
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hf_vert, hf_edge⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
  · simp only [cutCycleFun, Finset.union_eq_empty] at hv
    obtain ⟨⟨hvf, hvL⟩, hvR⟩ := hv
    obtain ⟨e_n, hve_n, hce_n⟩ := hf_vert ⟨v.1 + m, by omega⟩ hvf c
    obtain ⟨idx, rfl⟩ := cycleEdge_surj hn e_n
    rw [mem_cycleEdge_iff] at hve_n
    rcases hve_n with hidx | hidx_succ
    · have hidx_val : idx.1 = v.1 + m := (congrArg Fin.val hidx).symm
      have hv_not_last : v.1 ≠ n - m - 1 := fun hlast ↦ by
        simp only [hlast, ↓reduceIte] at hvR
        have heq : idx = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at hce_n
        exact Finset.notMem_empty c (hvR ▸ hce_n)
      refine ⟨pathEdge (n - m) v.1 (by omega), by simp, ?_⟩
      dsimp only [cutCycleFun]; rw [shiftCycleEdge_pathEdge]
      have heq : (⟨v.1 + m, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
      rwa [heq]
    · have hsucc_val := fin_val_add_one (n := n) (by omega) idx
      have hidx_lt : idx.1 + 1 < n := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hsucc_val
        have : v.1 + m = 0 := (congrArg Fin.val hidx_succ).trans hsucc_val
        omega
      simp only [hidx_lt, ↓reduceIte] at hsucc_val
      have hidx_val : idx.1 + 1 = v.1 + m :=
        hsucc_val.symm.trans (congrArg Fin.val hidx_succ).symm
      have hv_ne0 : v.1 ≠ 0 := fun hv0 ↦ by
        simp only [hv0, ↓reduceIte] at hvL
        have heq : idx = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at hce_n
        exact Finset.notMem_empty c (hvL ▸ hce_n)
      refine ⟨pathEdge (n - m) (v.1 - 1) (by omega), by simp only [mem_pathEdge_iff]; omega, ?_⟩
      dsimp only [cutCycleFun]; rw [shiftCycleEdge_pathEdge]
      have heq : (⟨v.1 - 1 + m, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
      rwa [heq]
  · obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    dsimp only [cutCycleFun] at he
    rw [shiftCycleEdge_pathEdge] at he
    have hjm_succ : ((⟨j + m, by omega⟩ : Fin n) + 1).1 = j + m + 1 := by
      rw [mkFin_add_one _ (show j + m + 1 < n by omega) rfl]
    rcases hf_edge (cycleEdge n hn ⟨j + m, by omega⟩) he c with
      ⟨w, hw, hcw⟩ | ⟨e_n, hne, ⟨w, hw1, hw2⟩, hce_n⟩
    · rw [mem_cycleEdge_iff] at hw
      have hw_vals : w.1 = j + m ∨ w.1 = j + m + 1 := by
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hjm_succ
      let u : Fin (n - m) := ⟨w.1 - m, by omega⟩
      refine Or.inl ⟨u, by simp only [mem_pathEdge_iff, u]; omega, ?_⟩
      dsimp only [cutCycleFun, u]
      have hu_eq : (⟨w.1 - m + m, by omega⟩ : Fin n) = w := Fin.ext (by dsimp only; omega)
      rw [hu_eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hcw)
    · obtain ⟨idx, rfl⟩ := cycleEdge_surj hn e_n
      have hidx_ne : idx.1 ≠ j + m :=
        fun h ↦ hne (congrArg (cycleEdge n hn) (Fin.ext (by dsimp only; exact h)))
      rw [mem_cycleEdge_iff] at hw1 hw2
      have hw_vals : w.1 = j + m ∨ w.1 = j + m + 1 := by
        rcases hw1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hjm_succ
      rcases hw_vals with hw_left | hw_right
      · have hidx_succ_eq : idx + 1 = w := by
          rcases hw2 with rfl | h2
          · exact absurd hw_left hidx_ne
          · exact h2.symm
        have hidx_val : idx.1 = j + m - 1 := by
          have hv := fin_val_add_one (n := n) (by omega) idx
          have h1 := congrArg Fin.val hidx_succ_eq
          rw [hw_left] at h1; split_ifs at hv <;> omega
        by_cases hj0 : j = 0
        · subst hj0
          have hidx_eq : idx = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx_eq] at hce_n
          refine Or.inl ⟨⟨0, by omega⟩, by simp, ?_⟩
          dsimp only [cutCycleFun]; simp only [↓reduceIte]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hce_n)
        · let e' := pathEdge (n - m) (j - 1) (by omega)
          have he'_ne : e' ≠ pathEdge (n - m) j hj :=
            fun h ↦ by have := pathEdge_inj _ _ h; omega
          refine Or.inr ⟨e', he'_ne, ⟨⟨j, by omega⟩, by simp, ?_⟩, ?_⟩
          · simp only [e', mem_pathEdge_iff]; omega
          · dsimp only [cutCycleFun, e']; rw [shiftCycleEdge_pathEdge]
            have heq : (⟨j - 1 + m, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
            rwa [heq]
      · have hidx_eq_w : idx = w := by
          rcases hw2 with rfl | h2
          · rfl
          · exfalso
            have hv := fin_val_add_one (n := n) (by omega) idx
            have h1 := congrArg Fin.val h2
            rw [hw_right] at h1; split_ifs at hv <;> omega
        have hidx_val : idx.1 = j + m + 1 := (congrArg Fin.val hidx_eq_w).trans hw_right
        by_cases hj_last : j + 1 = n - m - 1
        · have hidx_eq : idx = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx_eq] at hce_n
          refine Or.inl ⟨⟨n - m - 1, by omega⟩, by simp only [mem_pathEdge_iff]; omega, ?_⟩
          dsimp only [cutCycleFun]; simp only [↓reduceIte]
          exact Finset.mem_union_right _ hce_n
        · let e' := pathEdge (n - m) (j + 1) (by omega)
          have he'_ne : e' ≠ pathEdge (n - m) j hj :=
            fun h ↦ by have := pathEdge_inj _ _ h; omega
          refine Or.inr ⟨e', he'_ne, ⟨⟨j + 1, hj⟩, by simp, by simp [e']⟩, ?_⟩
          dsimp only [cutCycleFun, e']; rw [shiftCycleEdge_pathEdge]
          have heq : (⟨j + 1 + m, by omega⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
          rwa [heq]

private theorem middleRainbowDomWeight_cutCycleFun_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 2 ≤ n)
    [Fintype (cycleGraph n).edgeSet] [Fintype (pathGraph (n - m)).edgeSet]
    (f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)) :
    middleRainbowDomWeight (cutCycleFun hm1 hmn f) +
      ((∑ i ∈ Finset.range m,
          if hi : i < n then (f (Sum.inl ⟨i, hi⟩)).card else 0) +
        ∑ i ∈ Finset.range (m - 1),
          if hi : i < n then (f (Sum.inr (cycleEdge n (by omega) ⟨i, hi⟩))).card else 0) ≤
      middleRainbowDomWeight f := by
  have hn : 3 ≤ n := by omega
  let g := cutCycleFun hm1 hmn f
  rw [middleRainbowDomWeight_eq_add g, middleRainbowDomWeight_eq_add f,
    sum_pathGraph_edgeSet, sum_cycleGraph_edgeSet hn]
  let fv : ℕ → ℕ := fun i ↦ if hi : i < n then (f (Sum.inl ⟨i, hi⟩)).card else 0
  let fe : ℕ → ℕ := fun i ↦
    if hi : i < n then (f (Sum.inr (cycleEdge n hn ⟨i, hi⟩))).card else 0
  have hfv_all : ∑ w : Fin n, (f (Sum.inl w)).card =
      ∑ i ∈ Finset.range m, fv i + ∑ j ∈ Finset.range (n - m), fv (j + m) := by
    calc
      ∑ w : Fin n, (f (Sum.inl w)).card
          = ∑ i ∈ Finset.range n, fv i := by
              rw [← Fin.sum_univ_eq_sum_range]
              exact Finset.sum_congr rfl fun w _ ↦ by simp [fv, w.2]
      _ = ∑ i ∈ Finset.range (m + (n - m)), fv i :=
            congrArg (fun k ↦ ∑ i ∈ Finset.range k, fv i) (by omega)
      _ = ∑ i ∈ Finset.range m, fv i + ∑ j ∈ Finset.range (n - m), fv (j + m) := by
            rw [Finset.sum_range_add]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ congrArg fv (Nat.add_comm m j)
  have hfe_all : ∑ idx : Fin n, (f (Sum.inr (cycleEdge n hn idx))).card =
      ∑ i ∈ Finset.range (m - 1), fe i + fe (m - 1) +
        ∑ j ∈ Finset.range (n - m - 1), fe (j + m) + fe (n - 1) := by
    calc
      ∑ idx : Fin n, (f (Sum.inr (cycleEdge n hn idx))).card
          = ∑ i ∈ Finset.range n, fe i := by
              rw [← Fin.sum_univ_eq_sum_range]
              exact Finset.sum_congr rfl fun idx _ ↦ by simp [fe, idx.2]
      _ = ∑ i ∈ Finset.range (((m - 1) + 1 + (n - m - 1)) + 1), fe i :=
            congrArg (fun k ↦ ∑ i ∈ Finset.range k, fe i) (by omega)
      _ = ∑ i ∈ Finset.range (m - 1), fe i + fe (m - 1) +
            ∑ j ∈ Finset.range (n - m - 1), fe (j + m) + fe (n - 1) := by
            rw [Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_range_succ]
            rw [show m - 1 + 1 + (n - m - 1) = n - 1 by omega, show m - 1 + 1 = m by omega]
            congr 2
            exact Finset.sum_congr rfl fun j _ ↦ congrArg fe (Nat.add_comm m j)
  have hgv : ∑ v : Fin (n - m), (g (Sum.inl v)).card ≤
      ∑ j ∈ Finset.range (n - m), fv (j + m) + fe (m - 1) + fe (n - 1) := by
    have hpoint : ∑ v : Fin (n - m), (g (Sum.inl v)).card ≤
        ∑ v : Fin (n - m),
          (fv (v.1 + m) + (if v.1 = 0 then fe (m - 1) else 0) +
            (if v.1 = n - m - 1 then fe (n - 1) else 0)) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      dsimp only [g, cutCycleFun]
      refine ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans (le_of_eq ?_)
      have hfv_eq : (f (Sum.inl ⟨v.1 + m, by omega⟩)).card = fv (v.1 + m) := by
        simp [fv, show v.1 + m < n by omega]
      have heL_eq :
          (if v.1 = 0 then f (Sum.inr (cycleEdge n (by omega) ⟨m - 1, by omega⟩)) else ∅).card =
            if v.1 = 0 then fe (m - 1) else 0 := by
        split_ifs <;> simp [fe, show m - 1 < n by omega]
      have heR_eq :
          (if v.1 = n - m - 1 then
              f (Sum.inr (cycleEdge n (by omega) ⟨n - 1, by omega⟩))
            else ∅).card =
            if v.1 = n - m - 1 then fe (n - 1) else 0 := by
        split_ifs <;> simp [fe, show n - 1 < n by omega]
      rw [hfv_eq, heL_eq, heR_eq]
    refine hpoint.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun j ↦ fv (j + m)) (n - m),
      Fin.sum_univ_eq_sum_range (fun j ↦ if j = 0 then fe (m - 1) else 0) (n - m),
      Fin.sum_univ_eq_sum_range (fun j ↦ if j = n - m - 1 then fe (n - 1) else 0) (n - m),
      Finset.sum_ite_eq' (Finset.range (n - m)) 0,
      Finset.sum_ite_eq' (Finset.range (n - m)) (n - m - 1)]
    simp [show 0 < n - m by omega, show n - m - 1 < n - m by omega]
  have hge : ∑ j : Fin (n - m - 1),
        (g (Sum.inr (pathEdge (n - m) j.1 (by omega)))).card =
      ∑ j ∈ Finset.range (n - m - 1), fe (j + m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ fe (j + m)) (n - m - 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g, cutCycleFun]; rw [shiftCycleEdge_pathEdge]
    simp [fe, show j.1 + m < n by omega]
  rw [hfv_all, hfe_all, hge]
  dsimp only [fv, fe] at hgv ⊢
  omega

/-- Unified cycle-cutting reduction $C_n \to P_{n - m}$ (`main.tex` lines 527–532, 551–555). -/
private theorem exists_cut_cycle {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 2 ≤ n)
    [Fintype (cycleGraph n).edgeSet] [Fintype (pathGraph (n - m)).edgeSet]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) :
    ∃ g : Fin (n - m) ⊕ (pathGraph (n - m)).edgeSet → Finset (Fin 3),
      IsMiddleRainbowDomFun (pathGraph (n - m)) 3 g ∧
        middleRainbowDomWeight g +
          ((∑ i ∈ Finset.range m,
              if hi : i < n then (f (Sum.inl ⟨i, hi⟩)).card else 0) +
            ∑ i ∈ Finset.range (m - 1),
              if hi : i < n then (f (Sum.inr (cycleEdge n (by omega) ⟨i, hi⟩))).card else 0) ≤
          middleRainbowDomWeight f :=
  ⟨cutCycleFun hm1 hmn f, isMiddleRainbowDomFun_cutCycleFun hm1 hmn hf,
    middleRainbowDomWeight_cutCycleFun_le hm1 hmn f⟩

private theorem cut_one_vert_bound {n : ℕ} (hn : 4 ≤ n) [NeZero n]
    [Fintype (cycleGraph n).edgeSet] [Fintype (pathGraph (n - 1)).edgeSet]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) (k : Fin n) :
    middleRainbowDomNumber (pathGraph (n - 1)) 3 + (f (Sum.inl k)).card ≤
      middleRainbowDomWeight f := by
  have hf' := isMiddleRainbowDomFun_rotCycleFun k hf
  obtain ⟨g, hg, hgw⟩ := exists_cut_cycle (m := 1) (by omega) (by omega) hf'
  have hle := middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg
  rw [middleRainbowDomWeight_rotCycleFun] at hgw
  simp only [Finset.sum_range_one, Nat.sub_self, Finset.sum_range_zero, add_zero,
    show 0 < n by omega, ↓reduceDIte] at hgw
  have hk0 : rotCycleFun k f (Sum.inl ⟨0, by omega⟩) = f (Sum.inl k) := by
    have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    rw [h0, rotCycleFun_inl, zero_add]
  rw [hk0] at hgw
  omega

private theorem cut_two_verts_bound {n : ℕ} (hn : 4 ≤ n) [NeZero n]
    [Fintype (cycleGraph n).edgeSet] [Fintype (pathGraph (n - 2)).edgeSet]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) (k : Fin n) :
    middleRainbowDomNumber (pathGraph (n - 2)) 3 +
      ((f (Sum.inl k)).card + (f (Sum.inr (cycleEdge n (by omega) k))).card +
        (f (Sum.inl (k + 1))).card) ≤
      middleRainbowDomWeight f := by
  have hn3 : 3 ≤ n := by omega
  have hf' := isMiddleRainbowDomFun_rotCycleFun k hf
  obtain ⟨g, hg, hgw⟩ := exists_cut_cycle (m := 2) (by omega) (by omega) hf'
  have hle := middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg
  rw [middleRainbowDomWeight_rotCycleFun] at hgw
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show 0 < n by omega, show 1 < n by omega, ↓reduceDIte] at hgw
  have h0 : rotCycleFun k f (Sum.inl ⟨0, by omega⟩) = f (Sum.inl k) := by
    have h0' : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    rw [h0', rotCycleFun_inl, zero_add]
  have h1 : rotCycleFun k f (Sum.inl ⟨1, by omega⟩) = f (Sum.inl (k + 1)) := by
    have heq1 : (⟨1, by omega⟩ : Fin n) = 1 :=
      Fin.ext (by dsimp only; rw [Fin.val_one']; exact (Nat.mod_eq_of_lt (by omega)).symm)
    rw [heq1, rotCycleFun_inl, add_comm]
  have he0 : rotCycleFun k f (Sum.inr (cycleEdge n hn3 ⟨0, by omega⟩)) =
      f (Sum.inr (cycleEdge n hn3 k)) := by
    have h0' : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    rw [h0', rotCycleFun_inr_cycleEdge, zero_add]
  rw [h0, h1, he0] at hgw
  omega

private theorem three_le_incident_edges_card_of_inl_eq_empty {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) {k : Fin n}
    (hk : f (Sum.inl k) = ∅) :
    3 ≤ (f (Sum.inr (cycleEdge n hn (k - 1)))).card +
      (f (Sum.inr (cycleEdge n hn k))).card := by
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆
      f (Sum.inr (cycleEdge n hn (k - 1))) ∪ f (Sum.inr (cycleEdge n hn k)) := by
    intro c _
    obtain ⟨e, hke, hce⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf |>.1 k hk c
    obtain ⟨idx, rfl⟩ := cycleEdge_surj hn e
    rw [mem_cycleEdge_iff] at hke
    rcases hke with rfl | hsucc
    · exact Finset.mem_union_right _ hce
    · have hidx : idx = k - 1 := by rw [hsucc, add_sub_cancel_right]
      exact hidx ▸ Finset.mem_union_left _ hce
  calc
    3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _

private theorem univ_subset_neighbors_of_inr_eq_empty {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) {k : Fin n}
    (hk : f (Sum.inr (cycleEdge n hn k)) = ∅) :
    (Finset.univ : Finset (Fin 3)) ⊆
      f (Sum.inl k) ∪ f (Sum.inl (k + 1)) ∪
        f (Sum.inr (cycleEdge n hn (k - 1))) ∪ f (Sum.inr (cycleEdge n hn (k + 1))) := by
  intro c _
  rcases (isMiddleRainbowDomFun_iff _ _ _).mp hf |>.2 (cycleEdge n hn k) hk c with
    ⟨w, hw, hcw⟩ | ⟨e', hne, ⟨w, hw1, hw2⟩, hce'⟩
  · rw [mem_cycleEdge_iff] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hcw))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hcw))
  · obtain ⟨j, rfl⟩ := cycleEdge_surj hn e'
    have hjk : j ≠ k := fun h ↦ hne (congrArg (cycleEdge n hn) h)
    rw [mem_cycleEdge_iff] at hw1 hw2
    rcases hw1 with hw_eq | hw_eq
    · rw [hw_eq] at hw2
      rcases hw2 with rfl | hsucc
      · exact absurd rfl hjk
      · have hj : j = k - 1 := by rw [hsucc, add_sub_cancel_right]
        exact hj ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hce')
    · rw [hw_eq] at hw2
      rcases hw2 with rfl | hsucc
      · exact Finset.mem_union_right _ hce'
      · exact absurd (add_right_cancel hsucc).symm hjk

private theorem cycleTarget_le_of_no_isolated_colored_vert {n : ℕ} (hn : 4 ≤ n) [NeZero n]
    [Fintype (cycleGraph n).edgeSet]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f)
    (hinc : ∀ k : Fin n, f (Sum.inl k) ≠ ∅ →
      1 ≤ (f (Sum.inr (cycleEdge n (by omega) (k - 1)))).card +
        (f (Sum.inr (cycleEdge n (by omega) k))).card) :
    cycleTarget n ≤ middleRainbowDomWeight f := by
  have hn3 : 3 ≤ n := by omega
  let S : Fin n → ℕ := fun k ↦
    2 * (f (Sum.inl k)).card +
      (f (Sum.inr (cycleEdge n hn3 (k - 1)))).card +
      (f (Sum.inr (cycleEdge n hn3 k))).card
  have hS_ge : ∀ k : Fin n, 3 ≤ S k := fun k ↦ by
    dsimp only [S]
    by_cases hk : f (Sum.inl k) = ∅
    · have := three_le_incident_edges_card_of_inl_eq_empty hn3 hf hk; omega
    · have hpos : 1 ≤ (f (Sum.inl k)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hk)
      have := hinc k hk; omega
  have hsum_S : ∑ k : Fin n, S k = 2 * middleRainbowDomWeight f := by
    dsimp only [S]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      middleRainbowDomWeight_eq_add, sum_cycleGraph_edgeSet hn3]
    have hshift : ∑ k : Fin n, (f (Sum.inr (cycleEdge n hn3 (k - 1)))).card =
        ∑ k : Fin n, (f (Sum.inr (cycleEdge n hn3 k))).card :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin n))
        (fun k ↦ (f (Sum.inr (cycleEdge n hn3 k))).card)
    rw [hshift]; omega
  have h3n : 3 * n ≤ ∑ k : Fin n, S k := by
    calc
      3 * n = ∑ _k : Fin n, 3 := by simp [mul_comm]
      _ ≤ ∑ k : Fin n, S k := Finset.sum_le_sum fun k _ ↦ hS_ge k
  rw [hsum_S] at h3n
  dsimp only [cycleTarget]; split_ifs <;> omega

private noncomputable def reconfigCycleFun {n : ℕ} (hn3 : 3 ≤ n)
    (f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)) :
    Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)
  | Sum.inl v =>
      if v.1 = 0 ∨ v.1 = 3 ∨ v.1 = n - 3 then {0}
      else if v.1 = 1 ∨ v.1 = 2 ∨ v.1 = n - 2 ∨ v.1 = n - 1 then ∅
      else f (Sum.inl v)
  | Sum.inr e =>
      let i := (cycleEdgeEquiv n hn3).symm e
      if i.1 = 1 ∨ i.1 = n - 2 then Finset.univ
      else if i.1 = 0 ∨ i.1 = 2 ∨ i.1 = n - 3 ∨ i.1 = n - 1 then ∅
      else f (Sum.inr e)

private theorem isMiddleRainbowDomFun_reconfigCycleFun {n : ℕ} (hn3 : 3 ≤ n) (hn7 : 7 ≤ n)
    [NeZero n] {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f)
    (hcard_e₃_ge : 1 ≤ (f (Sum.inr (cycleEdge n hn3 ⟨3, by omega⟩))).card)
    (hcard_eₙ₄_ge : 1 ≤ (f (Sum.inr (cycleEdge n hn3 ⟨n - 4, by omega⟩))).card) :
    IsMiddleRainbowDomFun (cycleGraph n) 3 (reconfigCycleFun hn3 f) := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  let vₙ₁ : Fin n := ⟨n - 1, by omega⟩
  let vₙ₂ : Fin n := ⟨n - 2, by omega⟩
  let vₙ₃ : Fin n := ⟨n - 3, by omega⟩
  let vₙ₄ : Fin n := ⟨n - 4, by omega⟩
  have hv₀_succ : v₀ + 1 = v₁ := mkFin_add_one _ _ (by omega)
  have hv₁_succ : v₁ + 1 = v₂ := mkFin_add_one _ _ (by omega)
  have hvₙ₂_succ : vₙ₂ + 1 = vₙ₁ := mkFin_add_one _ _ (by omega)
  have hvₙ₃_succ : vₙ₃ + 1 = vₙ₂ := mkFin_add_one _ _ (by omega)
  have hg_e₁_univ : reconfigCycleFun hn3 f (Sum.inr (cycleEdge n hn3 v₁)) = Finset.univ := by
    dsimp only [reconfigCycleFun, v₁]; rw [cycleEdgeEquiv_symm_cycleEdge]; simp
  have hg_eₙ₂_univ : reconfigCycleFun hn3 f (Sum.inr (cycleEdge n hn3 vₙ₂)) = Finset.univ := by
    dsimp only [reconfigCycleFun, vₙ₂]; rw [cycleEdgeEquiv_symm_cycleEdge]; simp
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun v hgv c ↦ ?_, fun e hge c ↦ ?_⟩
  · dsimp only [reconfigCycleFun] at hgv
    split_ifs at hgv with hv_self hv_win
    · exact absurd hgv (Finset.singleton_ne_empty 0)
    · rcases hv_win with h1 | h2 | hn2 | hn1
      · exact ⟨cycleEdge n hn3 v₁, (mem_cycleEdge_iff hn3 v₁ v).mpr (Or.inl (Fin.ext h1)),
          hg_e₁_univ ▸ Finset.mem_univ c⟩
      · exact ⟨cycleEdge n hn3 v₁,
          (mem_cycleEdge_iff hn3 v₁ v).mpr (Or.inr (hv₁_succ ▸ Fin.ext h2)),
          hg_e₁_univ ▸ Finset.mem_univ c⟩
      · exact ⟨cycleEdge n hn3 vₙ₂, (mem_cycleEdge_iff hn3 vₙ₂ v).mpr (Or.inl (Fin.ext hn2)),
          hg_eₙ₂_univ ▸ Finset.mem_univ c⟩
      · exact ⟨cycleEdge n hn3 vₙ₂,
          (mem_cycleEdge_iff hn3 vₙ₂ v).mpr (Or.inr (hvₙ₂_succ ▸ Fin.ext hn1)),
          hg_eₙ₂_univ ▸ Finset.mem_univ c⟩
    · obtain ⟨e_n, hve_n, hce_n⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf |>.1 v hgv c
      obtain ⟨idx, rfl⟩ := cycleEdge_surj hn3 e_n
      have hidx_mid : 3 ≤ idx.1 ∧ idx.1 < n - 3 := by
        rw [mem_cycleEdge_iff] at hve_n
        rcases hve_n with rfl | hsucc
        · have := v.2; omega
        · have hv_succ := fin_val_add_one (n := n) (by omega) idx
          have h1 := congrArg Fin.val hsucc
          have := v.2; split_ifs at hv_succ <;> omega
      refine ⟨cycleEdge n hn3 idx, hve_n, ?_⟩
      dsimp only [reconfigCycleFun]; rw [cycleEdgeEquiv_symm_cycleEdge]
      split_ifs <;> first | exact hce_n | omega
  · obtain ⟨i, rfl⟩ := cycleEdge_surj hn3 e
    dsimp only [reconfigCycleFun] at hge; rw [cycleEdgeEquiv_symm_cycleEdge] at hge
    split_ifs at hge with hi_univ hi_win
    · exact absurd hge Finset.univ_nonempty.ne_empty
    · rcases hi_win with h0 | h2 | hn3_eq | hn1_eq
      · have hi_eq : i = v₀ := Fin.ext h0; subst hi_eq
        have hne : cycleEdge n hn3 v₁ ≠ cycleEdge n hn3 v₀ := fun h ↦ by
          have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp [v₀, v₁] at this; omega
        refine Or.inr ⟨cycleEdge n hn3 v₁, hne, ⟨v₁, ?_, by simp⟩,
          hg_e₁_univ ▸ Finset.mem_univ c⟩
        rw [mem_cycleEdge_iff, hv₀_succ]; exact Or.inr rfl
      · have hi_eq : i = v₂ := Fin.ext h2; subst hi_eq
        have hne : cycleEdge n hn3 v₁ ≠ cycleEdge n hn3 v₂ := fun h ↦ by
          have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp [v₁, v₂] at this; omega
        refine Or.inr ⟨cycleEdge n hn3 v₁, hne, ⟨v₂, by simp, ?_⟩,
          hg_e₁_univ ▸ Finset.mem_univ c⟩
        rw [mem_cycleEdge_iff, hv₁_succ]; exact Or.inr rfl
      · have hi_eq : i = vₙ₃ := Fin.ext hn3_eq; subst hi_eq
        have hne : cycleEdge n hn3 vₙ₂ ≠ cycleEdge n hn3 vₙ₃ := fun h ↦ by
          have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp [vₙ₂, vₙ₃] at this; omega
        refine Or.inr ⟨cycleEdge n hn3 vₙ₂, hne, ⟨vₙ₂, ?_, by simp⟩,
          hg_eₙ₂_univ ▸ Finset.mem_univ c⟩
        rw [mem_cycleEdge_iff, hvₙ₃_succ]; exact Or.inr rfl
      · have hi_eq : i = vₙ₁ := Fin.ext hn1_eq; subst hi_eq
        have hne : cycleEdge n hn3 vₙ₂ ≠ cycleEdge n hn3 vₙ₁ := fun h ↦ by
          have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp [vₙ₂, vₙ₁] at this; omega
        refine Or.inr ⟨cycleEdge n hn3 vₙ₂, hne, ⟨vₙ₁, by simp, ?_⟩,
          hg_eₙ₂_univ ▸ Finset.mem_univ c⟩
        rw [mem_cycleEdge_iff, hvₙ₂_succ]; exact Or.inr rfl
    · have hi_ne3 : i.1 ≠ 3 := fun h3 ↦ by
        have heq : i = ⟨3, by omega⟩ := Fin.ext h3
        rw [← heq, hge, Finset.card_empty] at hcard_e₃_ge; omega
      have hi_nen4 : i.1 ≠ n - 4 := fun hn4' ↦ by
        have heq : i = ⟨n - 4, by omega⟩ := Fin.ext hn4'
        rw [← heq, hge, Finset.card_empty] at hcard_eₙ₄_ge; omega
      have hi_mid : 4 ≤ i.1 ∧ i.1 < n - 4 := by have := i.2; omega
      have hi_succ_val : (i + 1).1 = i.1 + 1 := by
        rw [fin_val_add_one (by omega)]; split_ifs <;> omega
      have hi_sub_val : (i - 1).1 = i.1 - 1 := by
        rw [fin_val_sub_one (by omega)]; split_ifs <;> omega
      rcases (isMiddleRainbowDomFun_iff _ _ _).mp hf |>.2 (cycleEdge n hn3 i) hge c with
        ⟨w, hw, hcw⟩ | ⟨e', hne, ⟨w, hw1, hw2⟩, hce'⟩
      · have hw_mid : 4 ≤ w.1 ∧ w.1 < n - 3 := by
          rw [mem_cycleEdge_iff] at hw; rcases hw with rfl | rfl <;> omega
        refine Or.inl ⟨w, hw, ?_⟩
        dsimp only [reconfigCycleFun]; split_ifs <;> first | exact hcw | omega
      · obtain ⟨j, rfl⟩ := cycleEdge_surj hn3 e'
        have hji : j ≠ i := fun h ↦ hne (congrArg (cycleEdge n hn3) h)
        have hj_mid : 3 ≤ j.1 ∧ j.1 < n - 3 := by
          rw [mem_cycleEdge_iff] at hw1 hw2
          rcases hw1 with hw_eq | hw_eq
          · rw [hw_eq] at hw2
            rcases hw2 with rfl | hsucc
            · exact absurd rfl hji
            · have hj_eq : j = i - 1 := by rw [hsucc, add_sub_cancel_right]
              rw [hj_eq]; omega
          · rw [hw_eq] at hw2
            rcases hw2 with rfl | hsucc
            · omega
            · exact absurd (add_right_cancel hsucc).symm hji
        refine Or.inr ⟨cycleEdge n hn3 j, hne, ⟨w, hw1, hw2⟩, ?_⟩
        dsimp only [reconfigCycleFun]; rw [cycleEdgeEquiv_symm_cycleEdge]
        split_ifs <;> first | exact hce' | omega

private theorem middleRainbowDomWeight_reconfigCycleFun {n : ℕ} (hn3 : 3 ≤ n) (hn7 : 7 ≤ n)
    [Fintype (cycleGraph n).edgeSet]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hv0 : (f (Sum.inl ⟨0, by omega⟩)).card = 1)
    (hv1 : (f (Sum.inl ⟨1, by omega⟩)).card = 1)
    (hv2 : (f (Sum.inl ⟨2, by omega⟩)).card = 0)
    (hv3 : (f (Sum.inl ⟨3, by omega⟩)).card = 0)
    (hvn3 : (f (Sum.inl ⟨n - 3, by omega⟩)).card = 0)
    (hvn2 : (f (Sum.inl ⟨n - 2, by omega⟩)).card = 0)
    (hvn1 : (f (Sum.inl ⟨n - 1, by omega⟩)).card = 1)
    (he0 : f (Sum.inr (cycleEdge n hn3 ⟨0, by omega⟩)) = ∅)
    (he1 : (f (Sum.inr (cycleEdge n hn3 ⟨1, by omega⟩))).card = 1)
    (he2 : (f (Sum.inr (cycleEdge n hn3 ⟨2, by omega⟩))).card = 2)
    (hen3 : (f (Sum.inr (cycleEdge n hn3 ⟨n - 3, by omega⟩))).card = 2)
    (hen2 : (f (Sum.inr (cycleEdge n hn3 ⟨n - 2, by omega⟩))).card = 1)
    (hen1 : f (Sum.inr (cycleEdge n hn3 ⟨n - 1, by omega⟩)) = ∅) :
    middleRainbowDomWeight (reconfigCycleFun hn3 f) = middleRainbowDomWeight f := by
  let g := reconfigCycleFun hn3 f
  rw [middleRainbowDomWeight_eq_add g, middleRainbowDomWeight_eq_add f,
    sum_cycleGraph_edgeSet hn3, sum_cycleGraph_edgeSet hn3]
  congr 1
  · let gv : ℕ → ℕ := fun k ↦ if hk : k < n then (g (Sum.inl ⟨k, hk⟩)).card else 0
    let fv : ℕ → ℕ := fun k ↦ if hk : k < n then (f (Sum.inl ⟨k, hk⟩)).card else 0
    have hgs : ∑ v : Fin n, (g (Sum.inl v)).card = ∑ k ∈ Finset.range n, gv k := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun v _ ↦ by simp [gv, v.2]
    have hfs : ∑ v : Fin n, (f (Sum.inl v)).card = ∑ k ∈ Finset.range n, fv k := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun v _ ↦ by simp [fv, v.2]
    rw [hgs, hfs, show Finset.range n = Finset.range ((4 + (n - 7)) + 3) from
      congrArg Finset.range (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_range_zero, zero_add]
    have hmid : ∑ x ∈ Finset.range (n - 7), gv (4 + x) =
        ∑ x ∈ Finset.range (n - 7), fv (4 + x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      dsimp only [gv, fv, g, reconfigCycleFun]
      split_ifs <;> first | rfl | omega
    have h_eval : ∀ (k : ℕ) (hk : k < n), gv k =
        if k = 0 ∨ k = 3 ∨ k = n - 3 then 1
        else if k = 1 ∨ k = 2 ∨ k = n - 2 ∨ k = n - 1 then 0
        else fv k := fun k hk ↦ by
      dsimp only [gv, fv, g, reconfigCycleFun]; simp only [hk, ↓reduceDIte]
      split_ifs <;> simp
    have hgv0 : gv 0 = 1 := by simp [h_eval 0 (by omega)]
    have hgv1 : gv 1 = 0 := by
      rw [h_eval 1 (by omega)]; simp [show 1 ≠ n - 3 by omega]
    have hgv2 : gv 2 = 0 := by
      rw [h_eval 2 (by omega)]; simp [show 2 ≠ n - 3 by omega]
    have hgv3 : gv 3 = 1 := by simp [h_eval 3 (by omega)]
    have hgvn3 : gv (4 + (n - 7)) = 1 := by
      rw [show 4 + (n - 7) = n - 3 by omega, h_eval (n - 3) (by omega)]; simp
    have hgvn2 : gv (4 + (n - 7) + 1) = 0 := by
      rw [show 4 + (n - 7) + 1 = n - 2 by omega, h_eval (n - 2) (by omega)]
      simp [show n - 2 ≠ 0 by omega, show n - 2 ≠ 3 by omega, show n - 2 ≠ n - 3 by omega]
    have hgvn1 : gv (4 + (n - 7) + 2) = 0 := by
      rw [show 4 + (n - 7) + 2 = n - 1 by omega, h_eval (n - 1) (by omega)]
      simp [show n - 1 ≠ 0 by omega, show n - 1 ≠ 3 by omega, show n - 1 ≠ n - 3 by omega]
    have hfv0 : fv 0 = 1 := by simpa [fv, show 0 < n by omega] using hv0
    have hfv1 : fv 1 = 1 := by simpa [fv, show 1 < n by omega] using hv1
    have hfv2 : fv 2 = 0 := by simpa [fv, show 2 < n by omega] using hv2
    have hfv3 : fv 3 = 0 := by simpa [fv, show 3 < n by omega] using hv3
    have hfvn3 : fv (4 + (n - 7)) = 0 := by
      rw [show 4 + (n - 7) = n - 3 by omega]; simpa [fv, show n - 3 < n by omega] using hvn3
    have hfvn2 : fv (4 + (n - 7) + 1) = 0 := by
      rw [show 4 + (n - 7) + 1 = n - 2 by omega]; simpa [fv, show n - 2 < n by omega] using hvn2
    have hfvn1 : fv (4 + (n - 7) + 2) = 1 := by
      rw [show 4 + (n - 7) + 2 = n - 1 by omega]; simpa [fv, show n - 1 < n by omega] using hvn1
    omega
  · let ge : ℕ → ℕ :=
      fun k ↦ if hk : k < n then (g (Sum.inr (cycleEdge n hn3 ⟨k, hk⟩))).card else 0
    let fe : ℕ → ℕ :=
      fun k ↦ if hk : k < n then (f (Sum.inr (cycleEdge n hn3 ⟨k, hk⟩))).card else 0
    have hgs : ∑ i : Fin n, (g (Sum.inr (cycleEdge n hn3 i))).card =
        ∑ k ∈ Finset.range n, ge k := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ge, i.2]
    have hfs : ∑ i : Fin n, (f (Sum.inr (cycleEdge n hn3 i))).card =
        ∑ k ∈ Finset.range n, fe k := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [fe, i.2]
    rw [hgs, hfs, show Finset.range n = Finset.range ((3 + (n - 6)) + 3) from
      congrArg Finset.range (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_range_zero, zero_add]
    have hmid : ∑ x ∈ Finset.range (n - 6), ge (3 + x) =
        ∑ x ∈ Finset.range (n - 6), fe (3 + x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      dsimp only [ge, fe, g, reconfigCycleFun]
      simp only [show 3 + x < n by omega, ↓reduceDIte, cycleEdgeEquiv_symm_cycleEdge]
      split_ifs <;> first | rfl | omega
    have h_eval : ∀ (k : ℕ) (hk : k < n), ge k =
        if k = 1 ∨ k = n - 2 then 3
        else if k = 0 ∨ k = 2 ∨ k = n - 3 ∨ k = n - 1 then 0
        else fe k := fun k hk ↦ by
      dsimp only [ge, fe, g, reconfigCycleFun]
      simp only [hk, ↓reduceDIte, cycleEdgeEquiv_symm_cycleEdge]
      split_ifs <;> simp
    have hge0 : ge 0 = 0 := by
      rw [h_eval 0 (by omega)]; simp [show 0 ≠ n - 2 by omega]
    have hge1 : ge 1 = 3 := by simp [h_eval 1 (by omega)]
    have hge2 : ge 2 = 0 := by
      rw [h_eval 2 (by omega)]; simp [show 2 ≠ n - 2 by omega]
    have hgen3 : ge (3 + (n - 6)) = 0 := by
      rw [show 3 + (n - 6) = n - 3 by omega, h_eval (n - 3) (by omega)]
      simp [show n - 3 ≠ 1 by omega, show n - 3 ≠ n - 2 by omega]
    have hgen2 : ge (3 + (n - 6) + 1) = 3 := by
      rw [show 3 + (n - 6) + 1 = n - 2 by omega, h_eval (n - 2) (by omega)]; simp
    have hgen1 : ge (3 + (n - 6) + 2) = 0 := by
      rw [show 3 + (n - 6) + 2 = n - 1 by omega, h_eval (n - 1) (by omega)]
      simp [show n - 1 ≠ 1 by omega, show n - 1 ≠ n - 2 by omega]
    have hfe0 : fe 0 = 0 := by
      simpa [fe, show 0 < n by omega] using Finset.card_eq_zero.mpr he0
    have hfe1 : fe 1 = 1 := by simpa [fe, show 1 < n by omega] using he1
    have hfe2 : fe 2 = 2 := by simpa [fe, show 2 < n by omega] using he2
    have hfen3 : fe (3 + (n - 6)) = 2 := by
      rw [show 3 + (n - 6) = n - 3 by omega]; simpa [fe, show n - 3 < n by omega] using hen3
    have hfen2 : fe (3 + (n - 6) + 1) = 1 := by
      rw [show 3 + (n - 6) + 1 = n - 2 by omega]; simpa [fe, show n - 2 < n by omega] using hen2
    have hfen1 : fe (3 + (n - 6) + 2) = 0 := by
      rw [show 3 + (n - 6) + 2 = n - 1 by omega]
      simpa [fe, show n - 1 < n by omega] using Finset.card_eq_zero.mpr hen1
    omega

/-- Reconfiguration argument when vertex `0` has weight `1` and both incident edges are empty. -/
private theorem cycleTarget_le_of_isolated_singleton {n : ℕ} (hn3 : 3 ≤ n) (hn : 4 ≤ n) [NeZero n]
    (hmod0 : n % 3 ≠ 0) [Fintype (cycleGraph n).edgeSet]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f)
    (hA1 : ∀ k : Fin n,
      (f (Sum.inl k)).card + (f (Sum.inr (cycleEdge n hn3 k))).card +
        (f (Sum.inl (k + 1))).card ≤ 2)
    (hv_le1 : ∀ k : Fin n, (f (Sum.inl k)).card ≤ 1)
    (hv0 : (f (Sum.inl ⟨0, by omega⟩)).card = 1)
    (he_prev : f (Sum.inr (cycleEdge n hn3 ⟨n - 1, by omega⟩)) = ∅)
    (he0 : f (Sum.inr (cycleEdge n hn3 ⟨0, by omega⟩)) = ∅) :
    cycleTarget n ≤ middleRainbowDomWeight f := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let vₙ₁ : Fin n := ⟨n - 1, by omega⟩
  let vₙ₂ : Fin n := ⟨n - 2, by omega⟩
  have hcard_v₀ : (f (Sum.inl v₀)).card = 1 := hv0
  have hv₀_succ : v₀ + 1 = v₁ := mkFin_add_one _ _ (by omega)
  have hv₁_succ : v₁ + 1 = v₂ := mkFin_add_one _ _ (by omega)
  have hv₁_sub : v₁ - 1 = v₀ := mkFin_sub_one _ _ (by omega)
  have hv₂_sub : v₂ - 1 = v₁ := mkFin_sub_one _ _ (by omega)
  have hv₀_sub : v₀ - 1 = vₙ₁ :=
    Fin.ext (by rw [fin_val_sub_one (by omega)]; dsimp only [v₀, vₙ₁]; simp)
  have hvₙ₁_succ : vₙ₁ + 1 = v₀ := by rw [← hv₀_sub, sub_add_cancel]
  have hvₙ₁_sub : vₙ₁ - 1 = vₙ₂ := mkFin_sub_one _ _ (by omega)
  have hvₙ₂_succ : vₙ₂ + 1 = vₙ₁ := mkFin_add_one _ _ (by omega)
  have hcard_v₁ : (f (Sum.inl v₁)).card = 1 := by
    by_contra hne1
    have h0 : f (Sum.inl v₁) = ∅ := Finset.card_eq_zero.mp (by have := hv_le1 v₁; omega)
    have h3 := three_le_incident_edges_card_of_inl_eq_empty hn3 hf h0
    rw [hv₁_sub, he0, Finset.card_empty, zero_add] at h3
    have := hA1 v₁; omega
  have hcard_vₙ₁ : (f (Sum.inl vₙ₁)).card = 1 := by
    by_contra hne1
    have h0 : f (Sum.inl vₙ₁) = ∅ := Finset.card_eq_zero.mp (by have := hv_le1 vₙ₁; omega)
    have h3 := three_le_incident_edges_card_of_inl_eq_empty hn3 hf h0
    rw [hvₙ₁_sub, he_prev, Finset.card_empty, add_zero] at h3
    have hA := hA1 vₙ₂; rw [hvₙ₂_succ] at hA; omega
  have hcard_e₁_ge : 1 ≤ (f (Sum.inr (cycleEdge n hn3 v₁))).card := by
    have hsub := univ_subset_neighbors_of_inr_eq_empty hn3 hf he0
    rw [hv₀_succ, hv₀_sub, he_prev, Finset.union_empty] at hsub
    have h3 : 3 ≤ (f (Sum.inl v₀) ∪ f (Sum.inl v₁) ∪
        f (Sum.inr (cycleEdge n hn3 v₁))).card :=
      (Finset.card_fin 3).symm.trans_le (Finset.card_le_card hsub)
    have hle := h3.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hA_v₁ := hA1 v₁; rw [hv₁_succ] at hA_v₁
  have hcard_e₁ : (f (Sum.inr (cycleEdge n hn3 v₁))).card = 1 := by omega
  have hcard_v₂ : (f (Sum.inl v₂)).card = 0 := by omega
  have hf_v₂ : f (Sum.inl v₂) = ∅ := Finset.card_eq_zero.mp hcard_v₂
  have hcard_eₙ₂_ge : 1 ≤ (f (Sum.inr (cycleEdge n hn3 vₙ₂))).card := by
    have hsub := univ_subset_neighbors_of_inr_eq_empty hn3 hf he_prev
    rw [hvₙ₁_succ, hvₙ₁_sub, he0, Finset.union_empty] at hsub
    have h3 : 3 ≤ (f (Sum.inl vₙ₁) ∪ f (Sum.inl v₀) ∪
        f (Sum.inr (cycleEdge n hn3 vₙ₂))).card :=
      (Finset.card_fin 3).symm.trans_le (Finset.card_le_card hsub)
    have hle := h3.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hA_vₙ₂ := hA1 vₙ₂; rw [hvₙ₂_succ] at hA_vₙ₂
  have hcard_eₙ₂ : (f (Sum.inr (cycleEdge n hn3 vₙ₂))).card = 1 := by omega
  have hcard_vₙ₂ : (f (Sum.inl vₙ₂)).card = 0 := by omega
  have hf_vₙ₂ : f (Sum.inl vₙ₂) = ∅ := Finset.card_eq_zero.mp hcard_vₙ₂
  have hcard_e₂_ge : 2 ≤ (f (Sum.inr (cycleEdge n hn3 v₂))).card := by
    have h3 := three_le_incident_edges_card_of_inl_eq_empty hn3 hf hf_v₂
    rw [hv₂_sub, hcard_e₁] at h3; omega
  by_cases hn4 : n = 4
  · subst hn4
    have heq_v : vₙ₂ = v₂ := Fin.ext rfl
    rw [← heq_v, hcard_eₙ₂] at hcard_e₂_ge; omega
  by_cases hn5 : n = 5
  · subst hn5
    rw [middleRainbowDomWeight_eq_add, sum_cycleGraph_edgeSet hn3]
    have hv_sum : 3 ≤ ∑ v : Fin 5, (f (Sum.inl v)).card := by
      rw [Fin.sum_univ_five]
      have h0' : (0 : Fin 5) = v₀ := rfl
      have h1' : (1 : Fin 5) = v₁ := rfl
      have h2' : (2 : Fin 5) = v₂ := rfl
      have h3' : (3 : Fin 5) = vₙ₂ := rfl
      have h4' : (4 : Fin 5) = vₙ₁ := rfl
      rw [h0', h1', h2', h3', h4', hcard_v₀, hcard_v₁, hcard_vₙ₁]; omega
    have he_sum : 4 ≤ ∑ i : Fin 5, (f (Sum.inr (cycleEdge 5 hn3 i))).card := by
      rw [Fin.sum_univ_five]
      have h0' : (0 : Fin 5) = v₀ := rfl
      have h1' : (1 : Fin 5) = v₁ := rfl
      have h2' : (2 : Fin 5) = v₂ := rfl
      have h3' : (3 : Fin 5) = vₙ₂ := rfl
      have h4' : (4 : Fin 5) = vₙ₁ := rfl
      rw [h0', h1', h2', h3', h4', hcard_e₁, hcard_eₙ₂]; omega
    have hc5 : cycleTarget 5 = 7 := rfl
    rw [hc5]; omega
  have hn7 : 7 ≤ n := by omega
  let v₃ : Fin n := ⟨3, by omega⟩
  let vₙ₃ : Fin n := ⟨n - 3, by omega⟩
  let vₙ₄ : Fin n := ⟨n - 4, by omega⟩
  have hv₂_succ : v₂ + 1 = v₃ := mkFin_add_one _ _ (by omega)
  have hv₃_sub : v₃ - 1 = v₂ := mkFin_sub_one _ _ (by omega)
  have hvₙ₂_sub : vₙ₂ - 1 = vₙ₃ := mkFin_sub_one _ _ (by omega)
  have hvₙ₃_succ : vₙ₃ + 1 = vₙ₂ := mkFin_add_one _ _ (by omega)
  have hvₙ₃_sub : vₙ₃ - 1 = vₙ₄ := mkFin_sub_one _ _ (by omega)
  have hA_v₂ := hA1 v₂; rw [hv₂_succ] at hA_v₂
  have hcard_e₂ : (f (Sum.inr (cycleEdge n hn3 v₂))).card = 2 := by omega
  have hcard_v₃ : (f (Sum.inl v₃)).card = 0 := by omega
  have hf_v₃ : f (Sum.inl v₃) = ∅ := Finset.card_eq_zero.mp hcard_v₃
  have hcard_e₃_ge : 1 ≤ (f (Sum.inr (cycleEdge n hn3 v₃))).card := by
    have h3 := three_le_incident_edges_card_of_inl_eq_empty hn3 hf hf_v₃
    rw [hv₃_sub, hcard_e₂] at h3; omega
  have hcard_eₙ₃_ge : 2 ≤ (f (Sum.inr (cycleEdge n hn3 vₙ₃))).card := by
    have h3 := three_le_incident_edges_card_of_inl_eq_empty hn3 hf hf_vₙ₂
    rw [hvₙ₂_sub, hcard_eₙ₂] at h3; omega
  have hA_vₙ₃ := hA1 vₙ₃; rw [hvₙ₃_succ] at hA_vₙ₃
  have hcard_eₙ₃ : (f (Sum.inr (cycleEdge n hn3 vₙ₃))).card = 2 := by omega
  have hcard_vₙ₃ : (f (Sum.inl vₙ₃)).card = 0 := by omega
  have hf_vₙ₃ : f (Sum.inl vₙ₃) = ∅ := Finset.card_eq_zero.mp hcard_vₙ₃
  have hcard_eₙ₄_ge : 1 ≤ (f (Sum.inr (cycleEdge n hn3 vₙ₄))).card := by
    have h3 := three_le_incident_edges_card_of_inl_eq_empty hn3 hf hf_vₙ₃
    rw [hvₙ₃_sub, hcard_eₙ₃] at h3; omega
  have hg_dom := isMiddleRainbowDomFun_reconfigCycleFun hn3 hn7 hf hcard_e₃_ge hcard_eₙ₄_ge
  have hg_wt := middleRainbowDomWeight_reconfigCycleFun hn3 hn7 hv0 hcard_v₁ hcard_v₂ hcard_v₃
    hcard_vₙ₃ hcard_vₙ₂ hcard_vₙ₁ he0 hcard_e₁ hcard_e₂ hcard_eₙ₃ hcard_eₙ₂ he_prev
  classical
  have hcut := cut_two_verts_bound hn hg_dom v₁
  have hg_e₁_card : (reconfigCycleFun hn3 f (Sum.inr (cycleEdge n hn3 v₁))).card = 3 := by
    dsimp only [reconfigCycleFun, v₁]; rw [cycleEdgeEquiv_symm_cycleEdge]; simp
  rw [hg_wt, hg_e₁_card] at hcut
  have hpath := middleRainbowDomNumber_pathGraph (n := n - 2) (by omega)
  dsimp only [cycleTarget]
  split_ifs at hpath ⊢ <;> omega

private theorem cycleTarget_le_middleRainbowDomNumber {n : ℕ} (hn : 4 ≤ n)
    [Fintype (cycleGraph n).edgeSet] :
    cycleTarget n ≤ middleRainbowDomNumber (cycleGraph n) 3 := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq (cycleGraph n) 3
  rw [← hw]
  by_cases htriple : ∃ k : Fin n,
      3 ≤ (f (Sum.inl k)).card + (f (Sum.inr (cycleEdge n hn3 k))).card +
        (f (Sum.inl (k + 1))).card
  · obtain ⟨k, hk⟩ := htriple
    have hcut := cut_two_verts_bound hn hf k
    have hpath := middleRainbowDomNumber_pathGraph (n := n - 2) (by omega)
    dsimp only [cycleTarget]; split_ifs at hpath ⊢ <;> omega
  push Not at htriple
  have hA1 : ∀ k : Fin n,
      (f (Sum.inl k)).card + (f (Sum.inr (cycleEdge n hn3 k))).card +
        (f (Sum.inl (k + 1))).card ≤ 2 := fun k ↦ by have := htriple k; omega
  by_cases hv2 : ∃ k : Fin n, 2 ≤ (f (Sum.inl k)).card
  · obtain ⟨k, hk⟩ := hv2
    have hcut := cut_one_vert_bound hn hf k
    have hpath := middleRainbowDomNumber_pathGraph (n := n - 1) (by omega)
    dsimp only [cycleTarget]; split_ifs at hpath ⊢ <;> omega
  push Not at hv2
  have hv_le1 : ∀ k : Fin n, (f (Sum.inl k)).card ≤ 1 := fun k ↦ by have := hv2 k; omega
  by_cases hmod0_pos : n % 3 = 0 ∧ ∃ k : Fin n, 1 ≤ (f (Sum.inl k)).card
  · obtain ⟨hmod0, k, hk⟩ := hmod0_pos
    have hcut := cut_one_vert_bound hn hf k
    have hpath := middleRainbowDomNumber_pathGraph (n := n - 1) (by omega)
    dsimp only [cycleTarget]; split_ifs at hpath ⊢ <;> omega
  by_cases hinc : ∀ k : Fin n, f (Sum.inl k) ≠ ∅ →
      1 ≤ (f (Sum.inr (cycleEdge n hn3 (k - 1)))).card +
        (f (Sum.inr (cycleEdge n hn3 k))).card
  · exact cycleTarget_le_of_no_isolated_colored_vert hn hf hinc
  push Not at hinc
  obtain ⟨k₀, hk₀_ne, hk₀_inc⟩ := hinc
  have hk₀_pos : 1 ≤ (f (Sum.inl k₀)).card := Finset.card_pos.mpr hk₀_ne
  have hmod0 : n % 3 ≠ 0 := fun h0 ↦ hmod0_pos ⟨h0, k₀, hk₀_pos⟩
  have hk₀_card : (f (Sum.inl k₀)).card = 1 := by have := hv_le1 k₀; omega
  let f' := rotCycleFun k₀ f
  have hf' : IsMiddleRainbowDomFun (cycleGraph n) 3 f' :=
    isMiddleRainbowDomFun_rotCycleFun k₀ hf
  rw [← middleRainbowDomWeight_rotCycleFun k₀ f]
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
  have hn1_eq : (⟨n - 1, by omega⟩ : Fin n) = 0 - 1 :=
    Fin.ext (by rw [fin_val_sub_one (by omega)]; simp)
  apply cycleTarget_le_of_isolated_singleton hn3 hn hmod0 hf'
  · intro k
    dsimp only [f']
    rw [rotCycleFun_inl, rotCycleFun_inr_cycleEdge, rotCycleFun_inl, add_right_comm k 1 k₀]
    exact hA1 (k + k₀)
  · intro k
    dsimp only [f']; rw [rotCycleFun_inl]; exact hv_le1 (k + k₀)
  · dsimp only [f']; rw [h0_eq, rotCycleFun_inl, zero_add]; exact hk₀_card
  · dsimp only [f']; rw [hn1_eq, rotCycleFun_inr_cycleEdge, zero_sub, neg_add_eq_sub]
    exact Finset.card_eq_zero.mp (by omega)
  · dsimp only [f']; rw [h0_eq, rotCycleFun_inr_cycleEdge, zero_add]
    exact Finset.card_eq_zero.mp (by omega)

end LowerBounds

/-! ### 4. Main Result (`prop:cycle`) -/

section MainResult

/-- Proposition (`prop:cycle`): for every cycle graph $C_n$ (`cycleGraph n`) of order $n \ge 3$,
$\gamma_{r3}^\star(C_n)$ equals $(4n + 2)/3$ if $n \equiv 1 \pmod 3$, $(4n + 1)/3$ if
$n \equiv 2 \pmod 3$, and $4n / 3$ if $n \equiv 0 \pmod 3$. -/
theorem middleRainbowDomNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    [Fintype (cycleGraph n).edgeSet] :
    middleRainbowDomNumber (cycleGraph n) 3 =
      if n % 3 = 1 then (4 * n + 2) / 3
      else if n % 3 = 2 then (4 * n + 1) / 3
      else (4 * n) / 3 := by
  by_cases hn3 : n = 3
  · subst hn3
    let iso : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
      cycleGraph_three_eq_top ▸ SimpleGraph.Iso.refl
    rw [Iso.middleRainbowDomNumber_eq iso 3, middleRainbowDomNumber_top_fin_three]
    rfl
  · have hn4 : 4 ≤ n := by omega
    exact le_antisymm
      (middleRainbowDomNumber_cycleGraph_le hn4)
      (cycleTarget_le_middleRainbowDomNumber hn4)

end MainResult

end Papers.arxiv_2011_08635

end
