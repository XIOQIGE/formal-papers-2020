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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2011_08635.Defs

import Papers.arxiv_2011_08635.SpecialTrees

/-!
# Middle 3-Rainbow Domination Number of Paths (`arXiv:2011.08635v1`, Section 3, `prop:path`)

Exact determination of $\gamma_{r3}^\star(P_n)$ on canonical path graphs `SimpleGraph.pathGraph n`
for all $n \ge 2$ (Proposition `prop:path` of Kijung Kim, *"On $k$-rainbow domination in middle
graphs"*, `arXiv:2011.08635v1`), together with the uniform linear lower bound
$4n \le 3\gamma_{r3}^\star(P_n) + 1$ and canonical indexing of edges of `pathGraph n`.

## Main declarations

- `Papers.arxiv_2011_08635.pathEdge`, `mem_pathEdge_iff`, `pathEdge_inj`, `pathEdge_surj`,
  `pathEdgeEquiv`, `sum_pathGraph_edgeSet`: canonical parameterization of `(pathGraph n).edgeSet`.
- `Papers.arxiv_2011_08635.four_mul_le_three_mul_middleRainbowDomNumber_pathGraph_add_one`:
  uniform lower bound $4n \le 3\gamma_{r3}^\star(P_n) + 1$ for $n \ge 2$.
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_pathGraph`: Proposition `prop:path` evaluating
  $\gamma_{r3}^\star(P_n)$ modulo $3$ for all $n \ge 2$.

## Proof notes

For the lower bound in `prop:path` (`main.tex` lines 448–466), we formalize the paper's prefix
tail-cutting operation $P_n \to P_{n-k}$ merging edge $v_k v_{k+1}$ into vertex $v_{k+1}$, and
combine it with an exhaustive prefix weight dichotomy over $k \in \{3, 4, 5, 6\}$ (which also
covers the $(1, 0, 1, 1, 0)$ prefix configuration at $\sum_{i=1}^5 |f(x_i)| = 3$) to establish
$4n \le 3\omega(f) + 1$ uniformly for all $n \ge 2$ by strong induction on $n$, using
`middleRainbowDomNumber_starGraph` for the base case $P_2 \cong K_{1,1}$.

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 3, Proposition
  `prop:path` (lines 425–496).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

/-! ### 1. Canonical Edge Parameterization of `pathGraph n` -/

section PathEdges

/-- Canonical consecutive edge `{i, i + 1}` in `pathGraph n` for `i + 1 < n`. -/
def pathEdge (n i : ℕ) (hi : i + 1 < n) : (pathGraph n).edgeSet :=
  ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩), pathGraph_adj.mpr (Or.inl rfl)⟩

/-- Definitional expansion of `pathEdge`. -/
lemma pathEdge_def (n i : ℕ) (hi : i + 1 < n) :
    pathEdge n i hi = ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩), pathGraph_adj.mpr (Or.inl rfl)⟩ :=
  (rfl)

/-- Underlying `Sym2 (Fin n)` pair of `pathEdge n i hi`. -/
theorem pathEdge_coe (n i : ℕ) (hi : i + 1 < n) :
    (pathEdge n i hi : Sym2 (Fin n)) = s(⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
  rw [pathEdge]

/-- Proof-irrelevance congruence in the index `i` for `pathEdge`. -/
theorem pathEdge_congr {n i₁ i₂ : ℕ} (h₁ : i₁ + 1 < n) (h₂ : i₂ + 1 < n) (h : i₁ = i₂) :
    pathEdge n i₁ h₁ = pathEdge n i₂ h₂ := by
  subst h; rfl

/-- Incidence characterization for `pathEdge n i hi`. -/
@[simp]
theorem mem_pathEdge_iff {n i : ℕ} (hi : i + 1 < n) (v : Fin n) :
    v ∈ (pathEdge n i hi : Sym2 (Fin n)) ↔ v.1 = i ∨ v.1 = i + 1 := by
  simp [pathEdge, Sym2.mem_iff, Fin.ext_iff]

/-- Distinct starting indices determine distinct edges of `pathGraph n`. -/
theorem pathEdge_inj {n i₁ i₂ : ℕ} (h₁ : i₁ + 1 < n) (h₂ : i₂ + 1 < n)
    (heq : pathEdge n i₁ h₁ = pathEdge n i₂ h₂) : i₁ = i₂ := by
  have hval : s((⟨i₁, by omega⟩ : Fin n), ⟨i₁ + 1, h₁⟩) =
      s(⟨i₂, by omega⟩, ⟨i₂ + 1, h₂⟩) := congrArg Subtype.val heq
  rw [Sym2.eq_iff] at hval
  rcases hval with ⟨h, _⟩ | ⟨h, h'⟩
  · exact congrArg Fin.val h
  · have h1 : i₁ = i₂ + 1 := congrArg Fin.val h
    have h2 : i₁ + 1 = i₂ := congrArg Fin.val h'
    omega

/-- Every edge of `pathGraph n` is of the form `pathEdge n i hi` for some `i` with `i + 1 < n`. -/
theorem pathEdge_surj {n : ℕ} (e : (pathGraph n).edgeSet) :
    ∃ (i : ℕ) (hi : i + 1 < n), e = pathEdge n i hi := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, pathGraph_adj] at hs
  rcases hs with huv | hvu
  · refine ⟨u.1, by omega, Subtype.ext ?_⟩
    simp [pathEdge, huv]
  · refine ⟨v.1, by omega, Subtype.ext ?_⟩
    change s(u, v) = s(⟨v.1, by omega⟩, ⟨v.1 + 1, by omega⟩)
    rw [Sym2.eq_swap]
    simp [hvu]

/-- Canonical equivalence `Fin (n - 1) ≃ (pathGraph n).edgeSet`. -/
noncomputable def pathEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (pathGraph n).edgeSet :=
  Equiv.ofBijective (fun j : Fin (n - 1) ↦ pathEdge n j.1 (by omega))
    ⟨fun j₁ j₂ h ↦ Fin.ext (pathEdge_inj _ _ h), fun e ↦ by
      obtain ⟨i, hi, rfl⟩ := pathEdge_surj e
      exact ⟨⟨i, by omega⟩, rfl⟩⟩

@[simp]
theorem pathEdgeEquiv_apply {n : ℕ} (j : Fin (n - 1)) :
    pathEdgeEquiv n j = pathEdge n j.1 (by omega) := by
  rw [pathEdgeEquiv]
  rfl

/-- Reindex a sum over `(pathGraph n).edgeSet` along `Fin (n - 1)`. -/
theorem sum_pathGraph_edgeSet {n : ℕ} [Fintype (pathGraph n).edgeSet]
    {M : Type*} [AddCommMonoid M] (φ : (pathGraph n).edgeSet → M) :
    ∑ e : (pathGraph n).edgeSet, φ e =
      ∑ j : Fin (n - 1), φ (pathEdge n j.1 (by omega)) :=
  (Fintype.sum_equiv (pathEdgeEquiv n)
    (fun j ↦ φ (pathEdge n j.1 (by omega))) φ fun _ ↦ by simp).symm

end PathEdges

/-! ### 2. Indexed Color Assignments and Local Domination Bounds -/

section LowerBoundHelpers

/-- Zero-extended color set assigned to vertex `i` of `pathGraph n`. -/
private def pathVertSet {n : ℕ} (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3))
    (i : ℕ) : Finset (Fin 3) :=
  if hi : i < n then f (Sum.inl ⟨i, hi⟩) else ∅

/-- Zero-extended color set assigned to edge `{i, i + 1}` of `pathGraph n`. -/
private def pathEdgeSet {n : ℕ} (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3))
    (i : ℕ) : Finset (Fin 3) :=
  if hi : i + 1 < n then f (Sum.inr (pathEdge n i hi)) else ∅

private theorem pathVertSet_of_lt {n i : ℕ} (hi : i < n)
    (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)) :
    pathVertSet f i = f (Sum.inl ⟨i, hi⟩) := by
  simp [pathVertSet, hi]

private theorem pathEdgeSet_of_lt {n i : ℕ} (hi : i + 1 < n)
    (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)) :
    pathEdgeSet f i = f (Sum.inr (pathEdge n i hi)) := by
  simp [pathEdgeSet, hi]

private theorem pathEdgeSet_of_not_lt {n i : ℕ} (hi : ¬ (i + 1 < n))
    (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)) :
    pathEdgeSet f i = ∅ := by
  simp [pathEdgeSet, hi]

private theorem middleRainbowDomWeight_pathGraph_eq {n : ℕ} [Fintype (pathGraph n).edgeSet]
    (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)) :
    middleRainbowDomWeight f =
      ∑ i ∈ Finset.range n, (pathVertSet f i).card +
        ∑ i ∈ Finset.range (n - 1), (pathEdgeSet f i).card := by
  rw [middleRainbowDomWeight_eq_add]
  have hv : ∑ v : Fin n, (f (Sum.inl v)).card =
      ∑ i ∈ Finset.range n, (pathVertSet f i).card := by
    calc
      ∑ v : Fin n, (f (Sum.inl v)).card
          = ∑ v : Fin n, (pathVertSet f v.1).card :=
              Finset.sum_congr rfl fun v _ ↦ by rw [pathVertSet_of_lt v.2 f]
      _ = ∑ i ∈ Finset.range n, (pathVertSet f i).card :=
          Fin.sum_univ_eq_sum_range (fun i ↦ (pathVertSet f i).card) n
  have he : ∑ e : (pathGraph n).edgeSet, (f (Sum.inr e)).card =
      ∑ i ∈ Finset.range (n - 1), (pathEdgeSet f i).card := by
    rw [sum_pathGraph_edgeSet]
    calc
      ∑ j : Fin (n - 1), (f (Sum.inr (pathEdge n j.1 (by omega)))).card
          = ∑ j : Fin (n - 1), (pathEdgeSet f j.1).card :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hj : j.1 + 1 < n := by omega
                rw [pathEdgeSet_of_lt hj f]
      _ = ∑ i ∈ Finset.range (n - 1), (pathEdgeSet f i).card :=
          Fin.sum_univ_eq_sum_range (fun i ↦ (pathEdgeSet f i).card) (n - 1)
  rw [hv, he]

/-- If vertex `0` is uncolored, then edge `0` carries all `3` colors. -/
private theorem card_pathEdgeSet_zero_ge_of_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (pathGraph n) 3 f)
    (h0 : (pathVertSet f 0).card = 0) :
    3 ≤ (pathEdgeSet f 0).card := by
  obtain ⟨hfv, _⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  have h0lt : 0 < n := hn
  have hv0 : f (Sum.inl ⟨0, h0lt⟩) = ∅ := by
    rw [← Finset.card_eq_zero, ← pathVertSet_of_lt h0lt f]
    exact h0
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ pathEdgeSet f 0 := fun c _ ↦ by
    obtain ⟨e, hve, hce⟩ := hfv ⟨0, h0lt⟩ hv0 c
    obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    simp only [mem_pathEdge_iff] at hve
    have hj0 : j = 0 := by omega
    subst hj0
    rwa [pathEdgeSet_of_lt hj f]
  simpa using Finset.card_le_card hsub

/-- If vertex `i + 1` (`i + 1 < n`) is uncolored, its incident edges `i` and `i + 1` carry at
least `3` colors in total. -/
private theorem card_pathEdgeSet_succ_add_ge_of_eq_zero {n i : ℕ} (hin : i + 1 < n)
    {f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (pathGraph n) 3 f)
    (hi : (pathVertSet f (i + 1)).card = 0) :
    3 ≤ (pathEdgeSet f i).card + (pathEdgeSet f (i + 1)).card := by
  obtain ⟨hfv, _⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  have hvi : f (Sum.inl ⟨i + 1, hin⟩) = ∅ := by
    rw [← Finset.card_eq_zero, ← pathVertSet_of_lt hin f]
    exact hi
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ pathEdgeSet f i ∪ pathEdgeSet f (i + 1) := by
    intro c _
    obtain ⟨e, hve, hce⟩ := hfv ⟨i + 1, hin⟩ hvi c
    obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    simp only [mem_pathEdge_iff] at hve
    rcases hve with hji | hij
    · subst hji
      rw [pathEdgeSet_of_lt hj f]
      exact Finset.mem_union_right _ hce
    · have hj_eq : j = i := by omega
      subst hj_eq
      rw [pathEdgeSet_of_lt hj f]
      exact Finset.mem_union_left _ hce
  calc
    3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
    _ ≤ (pathEdgeSet f i ∪ pathEdgeSet f (i + 1)).card := Finset.card_le_card hsub
    _ ≤ (pathEdgeSet f i).card + (pathEdgeSet f (i + 1)).card := Finset.card_union_le _ _

/-- If edge `0` (`n ≥ 2`) is uncolored, then vertices `0, 1` and edge `1` carry at least `3`
colors in total. -/
private theorem card_edge_zero_dom_ge_of_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (pathGraph n) 3 f)
    (h0 : (pathEdgeSet f 0).card = 0) :
    3 ≤ (pathVertSet f 0).card + (pathVertSet f 1).card + (pathEdgeSet f 1).card := by
  obtain ⟨_, hfe⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  have h01 : 0 + 1 < n := by omega
  have he0 : f (Sum.inr (pathEdge n 0 h01)) = ∅ := by
    rw [← Finset.card_eq_zero, ← pathEdgeSet_of_lt h01 f]
    exact h0
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆
      pathVertSet f 0 ∪ pathVertSet f 1 ∪ pathEdgeSet f 1 := by
    intro c _
    rcases hfe (pathEdge n 0 h01) he0 c with
      ⟨v, hv, hcv⟩ | ⟨e', hne, ⟨v, hv0, hv'⟩, hce'⟩
    · simp only [mem_pathEdge_iff] at hv
      rcases hv with hv0 | hv1
      · have h0lt : 0 < n := by omega
        have hveq : v = ⟨0, h0lt⟩ := Fin.ext hv0
        subst hveq
        rw [pathVertSet_of_lt h0lt f]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hcv)
      · have h1lt : 1 < n := by omega
        have hveq : v = ⟨1, h1lt⟩ := Fin.ext hv1
        subst hveq
        rw [pathVertSet_of_lt h1lt f]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hcv)
    · obtain ⟨j, hj, rfl⟩ := pathEdge_surj e'
      have hj_ne : j ≠ 0 := fun h ↦ hne (pathEdge_congr hj h01 h)
      simp only [mem_pathEdge_iff] at hv0 hv'
      have hj1 : j = 1 := by omega
      subst hj1
      rw [pathEdgeSet_of_lt hj f]
      exact Finset.mem_union_right _ hce'
  calc
    3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
    _ ≤ (pathVertSet f 0 ∪ pathVertSet f 1 ∪ pathEdgeSet f 1).card := Finset.card_le_card hsub
    _ ≤ (pathVertSet f 0 ∪ pathVertSet f 1).card + (pathEdgeSet f 1).card :=
        Finset.card_union_le _ _
    _ ≤ (pathVertSet f 0).card + (pathVertSet f 1).card + (pathEdgeSet f 1).card := by
        gcongr
        exact Finset.card_union_le _ _

/-! ### 3. Tail-Cutting Reduction $P_n \to P_{n-k}$ and Prefix Weight Dichotomy -/

/-- Shift an edge of `pathGraph (n - k)` forward by `k` vertices into `pathGraph n`. -/
private def shiftPathEdge {n k : ℕ} (e : (pathGraph (n - k)).edgeSet) :
    (pathGraph n).edgeSet :=
  ⟨Sym2.map (fun u : Fin (n - k) ↦ (⟨u.1 + k, by omega⟩ : Fin n)) e.1, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, pathGraph_adj] at hs
    change (pathGraph n).Adj ⟨u.1 + k, _⟩ ⟨v.1 + k, _⟩
    rw [pathGraph_adj]
    dsimp only
    omega⟩

private theorem shiftPathEdge_pathEdge {n k j : ℕ} (hj : j + 1 < n - k) :
    shiftPathEdge (pathEdge (n - k) j hj) = pathEdge n (j + k) (by omega) := by
  apply Subtype.ext
  change s((⟨j + k, by omega⟩ : Fin n), ⟨(j + 1) + k, by omega⟩) =
    s(⟨j + k, by omega⟩, ⟨(j + k) + 1, by omega⟩)
  rw [Sym2.eq_iff]
  refine Or.inl ⟨rfl, Fin.ext ?_⟩
  dsimp only
  omega

/-- Tail-cutting lemma (`main.tex` lines 454–464): deleting the first `k` vertices (`1 ≤ k`,
`k + 2 ≤ n`) and merging edge `k - 1` into vertex `k` produces a middle $3$-rainbow dominating
function on `pathGraph (n - k)` saving at least `∑_{i < k} a_i + ∑_{i < k - 1} b_i` in weight. -/
private theorem exists_cut_tail {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    [Fintype (pathGraph n).edgeSet] [Fintype (pathGraph (n - k)).edgeSet]
    {f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (pathGraph n) 3 f) :
    ∃ g : Fin (n - k) ⊕ (pathGraph (n - k)).edgeSet → Finset (Fin 3),
      IsMiddleRainbowDomFun (pathGraph (n - k)) 3 g ∧
        middleRainbowDomWeight g +
          (∑ i ∈ Finset.range k, (pathVertSet f i).card +
            ∑ i ∈ Finset.range (k - 1), (pathEdgeSet f i).card) ≤
          middleRainbowDomWeight f := by
  obtain ⟨hf_vert, hf_edge⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  let g : Fin (n - k) ⊕ (pathGraph (n - k)).edgeSet → Finset (Fin 3) := fun
    | Sum.inl v =>
        if v.1 = 0 then
          f (Sum.inl ⟨k, by omega⟩) ∪ f (Sum.inr (pathEdge n (k - 1) (by omega)))
        else
          f (Sum.inl ⟨v.1 + k, by omega⟩)
    | Sum.inr e => f (Sum.inr (shiftPathEdge e))
  refine ⟨g, ?_, ?_⟩
  · rw [isMiddleRainbowDomFun_iff]
    refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
    · by_cases hv0 : v.1 = 0
      · simp only [g, hv0, ↓reduceIte, Finset.union_eq_empty] at hv
        obtain ⟨e_n, hve_n, hce_n⟩ := hf_vert ⟨k, by omega⟩ hv.1 c
        obtain ⟨j, hj, rfl⟩ := pathEdge_surj e_n
        simp only [mem_pathEdge_iff] at hve_n
        rcases hve_n with rfl | hjk
        · refine ⟨pathEdge (n - k) 0 (by omega), ?_, ?_⟩
          · simp only [mem_pathEdge_iff]; exact Or.inl hv0
          · dsimp only [g]
            rw [shiftPathEdge_pathEdge]
            simpa only [Nat.zero_add] using hce_n
        · have hj_eq : j = k - 1 := by omega
          subst hj_eq
          have hce' : c ∈ (∅ : Finset (Fin 3)) := hv.2 ▸ hce_n
          exact absurd hce' (Finset.notMem_empty c)
      · simp only [g, hv0, ↓reduceIte] at hv
        obtain ⟨e_n, hve_n, hce_n⟩ := hf_vert ⟨v.1 + k, by omega⟩ hv c
        obtain ⟨j, hj, rfl⟩ := pathEdge_surj e_n
        simp only [mem_pathEdge_iff] at hve_n
        have hjk : k ≤ j := by omega
        refine ⟨pathEdge (n - k) (j - k) (by omega), ?_, ?_⟩
        · simp only [mem_pathEdge_iff]; omega
        · dsimp only [g]
          rw [shiftPathEdge_pathEdge]
          have hsub_add : j - k + k = j := by omega
          rwa [pathEdge_congr _ hj hsub_add]
    · obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
      dsimp only [g] at he
      rw [shiftPathEdge_pathEdge] at he
      rcases hf_edge (pathEdge n (j + k) (by omega)) he c with
        ⟨w, hw, hcw⟩ | ⟨e_n, hne, ⟨w, hw1, hw2⟩, hce_n⟩
      · simp only [mem_pathEdge_iff] at hw
        have hwk : k ≤ w.1 := by omega
        let u : Fin (n - k) := ⟨w.1 - k, by omega⟩
        have hu_mem : u ∈ (pathEdge (n - k) j hj : Sym2 (Fin (n - k))) := by
          simp only [mem_pathEdge_iff, u]; omega
        refine Or.inl ⟨u, hu_mem, ?_⟩
        dsimp only [g, u]
        split_ifs with hu0
        · have hweq : w = ⟨k, by omega⟩ := by ext; dsimp only; omega
          exact Finset.mem_union_left _ (hweq ▸ hcw)
        · have hweq : (⟨w.1 - k + k, by omega⟩ : Fin n) = w := by ext; dsimp only; omega
          rwa [hweq]
      · obtain ⟨j₂, hj₂, rfl⟩ := pathEdge_surj e_n
        have hj₂_ne : j₂ ≠ j + k := fun h ↦ hne (pathEdge_congr hj₂ _ h)
        simp only [mem_pathEdge_iff] at hw1 hw2
        by_cases hj₂k : j₂ < k
        · have hj0 : j = 0 := by omega
          have hj₂_eq : j₂ = k - 1 := by omega
          subst hj0 hj₂_eq
          refine Or.inl ⟨⟨0, by omega⟩, by simp, ?_⟩
          dsimp only [g]
          simp only [↓reduceIte]
          exact Finset.mem_union_right _ hce_n
        · let e' : (pathGraph (n - k)).edgeSet := pathEdge (n - k) (j₂ - k) (by omega)
          have he'_ne : e' ≠ pathEdge (n - k) j hj := fun h ↦
            hj₂_ne (by have := pathEdge_inj _ _ h; omega)
          let u : Fin (n - k) := ⟨w.1 - k, by omega⟩
          refine Or.inr ⟨e', he'_ne, ⟨u, ?_, ?_⟩, ?_⟩
          · simp only [mem_pathEdge_iff, u]; omega
          · simp only [e', mem_pathEdge_iff, u]; omega
          · dsimp only [g, e']
            rw [shiftPathEdge_pathEdge]
            have hsub_add : j₂ - k + k = j₂ := by omega
            rwa [pathEdge_congr _ hj₂ hsub_add]
  · rw [middleRainbowDomWeight_pathGraph_eq g, middleRainbowDomWeight_pathGraph_eq f]
    have hgv : ∑ i ∈ Finset.range (n - k), (pathVertSet g i).card ≤
        (pathVertSet f k).card + (pathEdgeSet f (k - 1)).card +
          ∑ j ∈ Finset.range (n - k - 1), (pathVertSet f (k + 1 + j)).card := by
      have hrange : Finset.range (n - k) = Finset.range (1 + (n - k - 1)) :=
        congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_add, Finset.sum_range_one]
      have hg0 : (pathVertSet g 0).card ≤
          (pathVertSet f k).card + (pathEdgeSet f (k - 1)).card := by
        rw [pathVertSet_of_lt (by omega) g, pathVertSet_of_lt (by omega) f,
          pathEdgeSet_of_lt (by omega) f]
        simpa [g] using Finset.card_union_le
          (f (Sum.inl ⟨k, by omega⟩)) (f (Sum.inr (pathEdge n (k - 1) (by omega))))
      have hgtail : ∑ x ∈ Finset.range (n - k - 1), (pathVertSet g (1 + x)).card =
          ∑ j ∈ Finset.range (n - k - 1), (pathVertSet f (k + 1 + j)).card := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [pathVertSet_of_lt (by omega) g, pathVertSet_of_lt (by omega) f]
        have h1j : 1 + j ≠ 0 := by omega
        simp only [g, h1j, ↓reduceIte]
        congr 3
        ext
        dsimp only
        omega
      omega
    have hge : ∑ i ∈ Finset.range (n - k - 1), (pathEdgeSet g i).card =
        ∑ j ∈ Finset.range (n - k - 1), (pathEdgeSet f (k + j)).card := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [pathEdgeSet_of_lt (by omega) g, pathEdgeSet_of_lt (by omega) f]
      dsimp only [g]
      rw [shiftPathEdge_pathEdge]
      rw [pathEdge_congr _ _ (Nat.add_comm j k)]
    have hfv : ∑ i ∈ Finset.range n, (pathVertSet f i).card =
        ∑ i ∈ Finset.range k, (pathVertSet f i).card + (pathVertSet f k).card +
          ∑ j ∈ Finset.range (n - k - 1), (pathVertSet f (k + 1 + j)).card := by
      have hrange : Finset.range n = Finset.range (k + 1 + (n - k - 1)) :=
        congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
      simp only [Nat.add_zero]
    have hfe : ∑ i ∈ Finset.range (n - 1), (pathEdgeSet f i).card =
        ∑ i ∈ Finset.range (k - 1), (pathEdgeSet f i).card + (pathEdgeSet f (k - 1)).card +
          ∑ j ∈ Finset.range (n - k - 1), (pathEdgeSet f (k + j)).card := by
      have hrange : Finset.range (n - 1) = Finset.range ((k - 1 + 1) + (n - k - 1)) :=
        congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
      have hk1 : k - 1 + 1 = k := by omega
      simp only [hk1, Nat.add_zero]
    omega

/-- Prefix weight `Q_k(f) = ∑_{i < k} a_i + ∑_{i < k - 1} b_i` dropped when cutting `k`
vertices. -/
private def pathPrefixWeight {n : ℕ} (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3))
    (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (pathVertSet f i).card +
    ∑ i ∈ Finset.range (k - 1), (pathEdgeSet f i).card

private theorem pathPrefixWeight_eq_weight {n : ℕ} [Fintype (pathGraph n).edgeSet]
    (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)) :
    pathPrefixWeight f n = middleRainbowDomWeight f :=
  (middleRainbowDomWeight_pathGraph_eq f).symm

private theorem pathPrefixWeight_add_two {n m : ℕ}
    (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)) :
    pathPrefixWeight f (m + 2) =
      pathPrefixWeight f (m + 1) + (pathVertSet f (m + 1)).card + (pathEdgeSet f m).card := by
  dsimp only [pathPrefixWeight]
  rw [Finset.sum_range_succ (fun i ↦ (pathVertSet f i).card) (m + 1)]
  change (∑ i ∈ Finset.range (m + 1), (pathVertSet f i).card + (pathVertSet f (m + 1)).card) +
      ∑ i ∈ Finset.range (m + 1), (pathEdgeSet f i).card =
    (∑ i ∈ Finset.range (m + 1), (pathVertSet f i).card +
      ∑ i ∈ Finset.range m, (pathEdgeSet f i).card) +
      (pathVertSet f (m + 1)).card + (pathEdgeSet f m).card
  rw [Finset.sum_range_succ (fun i ↦ (pathEdgeSet f i).card) m]
  omega

/-- Exhaustive prefix dichotomy on $P_n$ ($n \ge 6$): every middle $3$-rainbow dominating function
satisfies $Q_3 \ge 4$, $Q_4 \ge 6$, $Q_5 \ge 7$, or $Q_6 \ge 8$. -/
private theorem pathPrefixWeight_dichotomy {n : ℕ} (hn : 6 ≤ n)
    {f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (pathGraph n) 3 f) :
    4 ≤ pathPrefixWeight f 3 ∨ 6 ≤ pathPrefixWeight f 4 ∨
      7 ≤ pathPrefixWeight f 5 ∨ 8 ≤ pathPrefixWeight f 6 := by
  have hq3 : pathPrefixWeight f 3 =
      (pathVertSet f 0).card + (pathVertSet f 1).card + (pathVertSet f 2).card +
        (pathEdgeSet f 0).card + (pathEdgeSet f 1).card := by
    dsimp only [pathPrefixWeight]
    simp [Finset.sum_range_succ]
    omega
  have hq4 := pathPrefixWeight_add_two (m := 2) f
  have hq5 := pathPrefixWeight_add_two (m := 3) f
  have hq6 := pathPrefixWeight_add_two (m := 4) f
  have hv0 := card_pathEdgeSet_zero_ge_of_eq_zero (by omega) hf
  have hv1 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 0) (by omega) hf
  have hv2 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 1) (by omega) hf
  have hv3 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 2) (by omega) hf
  have hv4 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 3) (by omega) hf
  have he0 := card_edge_zero_dom_ge_of_eq_zero (by omega) hf
  simp only [Nat.reduceAdd] at *
  omega

/-- Base case $P_2 \cong K_{1,1}$ via `middleRainbowDomNumber_starGraph`. -/
private theorem middleRainbowDomNumber_pathGraph_two :
    middleRainbowDomNumber (pathGraph 2) 3 = 3 := by
  classical
  let iso : pathGraph 2 ≃g starGraph (0 : Fin 2) :=
    { Equiv.refl (Fin 2) with
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  exact (Iso.middleRainbowDomNumber_eq iso 3).trans
    (middleRainbowDomNumber_starGraph (0 : Fin 2) (by decide))

/-- Strong-induction proof of $4n \le 3\omega(f) + 1$ for every middle $3$-rainbow dominating
function `f` on `pathGraph n` ($n \ge 2$). -/
private theorem four_mul_le_three_mul_weight_add_one :
    ∀ (n : ℕ), 2 ≤ n → ∀ [Fintype (pathGraph n).edgeSet]
      (f : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)),
      IsMiddleRainbowDomFun (pathGraph n) 3 f →
      4 * n ≤ 3 * middleRainbowDomWeight f + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn inst f hf
    classical
    have hcut : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ n → 4 * k ≤ 3 * pathPrefixWeight f k →
        4 * n ≤ 3 * middleRainbowDomWeight f + 1 := fun k hk hkn hqk ↦ by
      obtain ⟨g, hg, hgw⟩ := exists_cut_tail hk hkn hf
      have hrec := ih (n - k) (by omega) (by omega) g hg
      dsimp only [pathPrefixWeight] at hqk
      omega
    by_cases hn2 : n = 2
    · subst hn2
      have hle := middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hf
      have h2 : @middleRainbowDomNumber (Fin 2) _ (pathGraph 2) inst 3 = 3 := by
        convert middleRainbowDomNumber_pathGraph_two
      omega
    have hq3 : pathPrefixWeight f 3 =
        (pathVertSet f 0).card + (pathVertSet f 1).card + (pathVertSet f 2).card +
          (pathEdgeSet f 0).card + (pathEdgeSet f 1).card := by
      dsimp only [pathPrefixWeight]
      simp [Finset.sum_range_succ]
      omega
    have hv0 := card_pathEdgeSet_zero_ge_of_eq_zero (by omega) hf
    have hv1 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 0) (by omega) hf
    have hv2 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 1) (by omega) hf
    have he0 := card_edge_zero_dom_ge_of_eq_zero (by omega) hf
    simp only [Nat.reduceAdd] at hv1 hv2
    by_cases hn3 : n = 3
    · subst hn3
      rw [← pathPrefixWeight_eq_weight f]
      have hb2 : (pathEdgeSet f 2).card = 0 := by rw [pathEdgeSet_of_not_lt (by omega) f]; rfl
      omega
    by_cases hn4 : n = 4
    · subst hn4
      rw [← pathPrefixWeight_eq_weight f]
      have hq4 := pathPrefixWeight_add_two (m := 2) f
      have hv3 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 2) (by omega) hf
      have hb3 : (pathEdgeSet f 3).card = 0 := by rw [pathEdgeSet_of_not_lt (by omega) f]; rfl
      simp only [Nat.reduceAdd] at hq4 hv3
      omega
    by_cases hn5 : n = 5
    · subst hn5
      by_cases hcut3 : 4 ≤ pathPrefixWeight f 3
      · exact hcut 3 (by omega) (by omega) (by omega)
      · rw [← pathPrefixWeight_eq_weight f]
        have hq4 := pathPrefixWeight_add_two (m := 2) f
        have hq5 := pathPrefixWeight_add_two (m := 3) f
        have hv3 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 2) (by omega) hf
        have hv4 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 3) (by omega) hf
        have hb4 : (pathEdgeSet f 4).card = 0 := by rw [pathEdgeSet_of_not_lt (by omega) f]; rfl
        simp only [Nat.reduceAdd] at hq4 hq5 hv3 hv4
        omega
    by_cases hn6 : n = 6
    · subst hn6
      rcases pathPrefixWeight_dichotomy (by omega) hf with h3 | h4 | h5 | h6
      · exact hcut 3 (by omega) (by omega) (by omega)
      · exact hcut 4 (by omega) (by omega) (by omega)
      · rw [← pathPrefixWeight_eq_weight f]
        have hq6 := pathPrefixWeight_add_two (m := 4) f
        have hv5 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 4) (by omega) hf
        have hb5 : (pathEdgeSet f 5).card = 0 := by rw [pathEdgeSet_of_not_lt (by omega) f]; rfl
        simp only [Nat.reduceAdd] at hq6 hv5
        omega
      · rw [← pathPrefixWeight_eq_weight f]; omega
    by_cases hn7 : n = 7
    · subst hn7
      rcases pathPrefixWeight_dichotomy (by omega) hf with h3 | h4 | h5 | h6
      · exact hcut 3 (by omega) (by omega) (by omega)
      · exact hcut 4 (by omega) (by omega) (by omega)
      · exact hcut 5 (by omega) (by omega) (by omega)
      · rw [← pathPrefixWeight_eq_weight f]
        have hq7 := pathPrefixWeight_add_two (m := 5) f
        have hv6 := card_pathEdgeSet_succ_add_ge_of_eq_zero (i := 5) (by omega) hf
        have hb6 : (pathEdgeSet f 6).card = 0 := by rw [pathEdgeSet_of_not_lt (by omega) f]; rfl
        simp only [Nat.reduceAdd] at hq7 hv6
        omega
    -- Remaining general case: `8 ≤ n`
    rcases pathPrefixWeight_dichotomy (by omega) hf with h3 | h4 | h5 | h6
    · exact hcut 3 (by omega) (by omega) (by omega)
    · exact hcut 4 (by omega) (by omega) (by omega)
    · exact hcut 5 (by omega) (by omega) (by omega)
    · exact hcut 6 (by omega) (by omega) (by omega)

end LowerBoundHelpers

/-! ### 4. Upper-Bound Construction and Exact Formula (`prop:path`) -/

section UpperBoundAndMain

/-- Explicit periodic middle $3$-rainbow dominating function on `pathGraph n` (`main.tex` lines
470–494), giving $\{0\}$ to vertices $i \equiv 0 \pmod 3$, $\{0, 1, 2\}$ to edges
$\{3m + 1, 3m + 2\}$, and $\{1, 2\}$ to the final vertex $n - 1$ when $n \equiv 2 \pmod 3$. -/
private noncomputable def pathUpperFun (n : ℕ) :
    Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3) := by
  classical
  exact fun
    | Sum.inl v =>
        if v.1 % 3 = 0 then {0}
        else if n % 3 = 2 ∧ v.1 = n - 1 then {1, 2}
        else ∅
    | Sum.inr e =>
        if ∃ (m : ℕ) (_ : 3 * m + 2 < n), e = pathEdge n (3 * m + 1) (by omega) then Finset.univ
        else ∅

private theorem pathUpperFun_inr_pathEdge {n i : ℕ} (hi : i + 1 < n) :
    pathUpperFun n (Sum.inr (pathEdge n i hi)) =
      if i % 3 = 1 then Finset.univ else ∅ := by
  classical
  have hex : (∃ (m : ℕ) (_ : 3 * m + 2 < n),
      pathEdge n i hi = pathEdge n (3 * m + 1) (by omega)) ↔ i % 3 = 1 := by
    constructor
    · rintro ⟨m, _, heq⟩
      have := pathEdge_inj hi _ heq
      omega
    · intro hmod
      exact ⟨i / 3, by omega, pathEdge_congr hi _ (by omega)⟩
  dsimp only [pathUpperFun]
  by_cases hmod : i % 3 = 1
  · have hx := hex.mpr hmod
    simp only [hx, hmod, ↓reduceIte]
  · have hx := mt hex.mp hmod
    simp only [hx, hmod, ↓reduceIte]

private theorem isMiddleRainbowDomFun_pathUpperFun {n : ℕ} (hn : 2 ≤ n) :
    IsMiddleRainbowDomFun (pathGraph n) 3 (pathUpperFun n) := by
  classical
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
  · have hmod0 : v.1 % 3 ≠ 0 := by
      intro h0
      simp [pathUpperFun, h0] at hv
    have hnot_last : ¬ (n % 3 = 2 ∧ v.1 = n - 1) := by
      intro hlast
      have hn1_mod : (n - 1) % 3 ≠ 0 := by omega
      simp [pathUpperFun, hlast, hn1_mod] at hv
    have hrem : v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
    rcases hrem with h1 | h2
    · have hv_lt : v.1 + 1 < n := by omega
      refine ⟨pathEdge n v.1 hv_lt, by simp, ?_⟩
      rw [pathUpperFun_inr_pathEdge]
      simp only [h1, ↓reduceIte, Finset.mem_univ]
    · have hv_lt : (v.1 - 1) + 1 < n := by omega
      have h1 : (v.1 - 1) % 3 = 1 := by omega
      refine ⟨pathEdge n (v.1 - 1) hv_lt, ?_, ?_⟩
      · simp only [mem_pathEdge_iff]; omega
      · rw [pathUpperFun_inr_pathEdge]
        simp only [h1, ↓reduceIte, Finset.mem_univ]
  · obtain ⟨i, hi, rfl⟩ := pathEdge_surj e
    rw [pathUpperFun_inr_pathEdge] at he
    have hi_ne1 : i % 3 ≠ 1 := by
      intro h1
      simp only [h1, ↓reduceIte] at he
      exact Finset.univ_nonempty.ne_empty he
    have hirem : i % 3 = 0 ∨ i % 3 = 2 := by omega
    rcases hirem with hi0 | hi2
    · by_cases hi2_lt : i + 2 < n
      · let e' := pathEdge n (i + 1) (by omega)
        have hne : e' ≠ pathEdge n i hi := fun h ↦ by
          have := pathEdge_inj _ _ h; omega
        have hi1 : (i + 1) % 3 = 1 := by omega
        refine Or.inr ⟨e', hne, ⟨⟨i + 1, hi⟩, by simp, by simp [e']⟩, ?_⟩
        dsimp only [e']
        rw [pathUpperFun_inr_pathEdge]
        simp only [hi1, ↓reduceIte, Finset.mem_univ]
      · have hn1_mod : (n - 1) % 3 ≠ 0 := by omega
        have hlast : n % 3 = 2 ∧ i + 1 = n - 1 := by omega
        fin_cases c
        · refine Or.inl ⟨⟨i, by omega⟩, by simp, ?_⟩
          simp [pathUpperFun, hi0]
        · refine Or.inl ⟨⟨i + 1, hi⟩, by simp, ?_⟩
          simp [pathUpperFun, hlast, hn1_mod]
        · refine Or.inl ⟨⟨i + 1, hi⟩, by simp, ?_⟩
          simp [pathUpperFun, hlast, hn1_mod]
    · let e' := pathEdge n (i - 1) (by omega)
      have hne : e' ≠ pathEdge n i hi := fun h ↦ by
        have := pathEdge_inj _ _ h; omega
      have hi1 : (i - 1) % 3 = 1 := by omega
      refine Or.inr ⟨e', hne, ⟨⟨i, by omega⟩, by simp, ?_⟩, ?_⟩
      · dsimp only [e']
        simp only [mem_pathEdge_iff]
        omega
      · dsimp only [e']
        rw [pathUpperFun_inr_pathEdge]
        simp only [hi1, ↓reduceIte, Finset.mem_univ]

private theorem sum_range_mod_three_eq_zero (m : ℕ) :
    (∑ i ∈ Finset.range m, if i % 3 = 0 then 1 else 0) = (m + 2) / 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem sum_range_mod_three_eq_one_mul_three (m : ℕ) :
    (∑ i ∈ Finset.range m, if i % 3 = 1 then 3 else 0) = 3 * ((m + 1) / 3) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private theorem middleRainbowDomWeight_pathUpperFun {n : ℕ} (hn : 2 ≤ n)
    [Fintype (pathGraph n).edgeSet] :
    middleRainbowDomWeight (pathUpperFun n) =
      if n % 3 = 1 then (4 * n - 1) / 3
      else if n % 3 = 2 then (4 * n + 1) / 3
      else (4 * n) / 3 := by
  classical
  rw [middleRainbowDomWeight_pathGraph_eq]
  have hv_sum : ∑ i ∈ Finset.range n, (pathVertSet (pathUpperFun n) i).card =
      (n + 2) / 3 + (if n % 3 = 2 then 2 else 0) := by
    have hcongr : ∑ i ∈ Finset.range n, (pathVertSet (pathUpperFun n) i).card =
        ∑ i ∈ Finset.range n,
          ((if i % 3 = 0 then 1 else 0) + (if n % 3 = 2 ∧ i = n - 1 then 2 else 0)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [pathVertSet_of_lt hi (pathUpperFun n)]
      dsimp only [pathUpperFun]
      by_cases hi0 : i % 3 = 0
      · have hnot : ¬ (n % 3 = 2 ∧ i = n - 1) := by omega
        simp [hi0, hnot]
      · by_cases hlast : n % 3 = 2 ∧ i = n - 1
        · have hn1_mod : (n - 1) % 3 ≠ 0 := by omega
          have hc2 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
          simp [hlast, hn1_mod, hc2]
        · simp [hi0, hlast]
    rw [hcongr, Finset.sum_add_distrib, sum_range_mod_three_eq_zero]
    congr 1
    by_cases hn2 : n % 3 = 2
    · simp only [hn2, true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq' (Finset.range n) (n - 1) (fun _ ↦ 2)]
      simp [Finset.mem_range, show n - 1 < n by omega]
    · simp [hn2]
  have he_sum : ∑ i ∈ Finset.range (n - 1), (pathEdgeSet (pathUpperFun n) i).card =
      3 * (n / 3) := by
    have hcongr : ∑ i ∈ Finset.range (n - 1), (pathEdgeSet (pathUpperFun n) i).card =
        ∑ i ∈ Finset.range (n - 1), (if i % 3 = 1 then 3 else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [pathEdgeSet_of_lt (by omega) (pathUpperFun n), pathUpperFun_inr_pathEdge]
      by_cases hi1 : i % 3 = 1 <;> simp [hi1]
    rw [hcongr, sum_range_mod_three_eq_one_mul_three]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1]
  rw [hv_sum, he_sum]
  split_ifs <;> omega

/-- Uniform linear lower bound on paths: for every $n \ge 2$,
$4 n \le 3 \gamma_{r3}^\star(P_n) + 1$. -/
theorem four_mul_le_three_mul_middleRainbowDomNumber_pathGraph_add_one {n : ℕ} (hn : 2 ≤ n)
    [Fintype (pathGraph n).edgeSet] :
    4 * n ≤ 3 * middleRainbowDomNumber (pathGraph n) 3 + 1 := by
  obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq (pathGraph n) 3
  rw [← hw]
  exact four_mul_le_three_mul_weight_add_one n hn f hf

/-- Proposition (`prop:path`): for every path graph $P_n$ (`pathGraph n`) of order $n \ge 2$,
$\gamma_{r3}^\star(P_n)$ equals $(4n - 1)/3$ if $n \equiv 1 \pmod 3$, $(4n + 1)/3$ if
$n \equiv 2 \pmod 3$, and $4n / 3$ if $n \equiv 0 \pmod 3$. -/
theorem middleRainbowDomNumber_pathGraph {n : ℕ} (hn : 2 ≤ n)
    [Fintype (pathGraph n).edgeSet] :
    middleRainbowDomNumber (pathGraph n) 3 =
      if n % 3 = 1 then (4 * n - 1) / 3
      else if n % 3 = 2 then (4 * n + 1) / 3
      else (4 * n) / 3 := by
  apply le_antisymm
  · exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun
      (isMiddleRainbowDomFun_pathUpperFun hn)).trans_eq (middleRainbowDomWeight_pathUpperFun hn)
  · have hlb := four_mul_le_three_mul_middleRainbowDomNumber_pathGraph_add_one hn
    split_ifs <;> omega

end UpperBoundAndMain

end Papers.arxiv_2011_08635

end
