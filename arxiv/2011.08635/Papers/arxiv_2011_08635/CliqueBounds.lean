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

public import Papers.arxiv_2011_08635.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Middle 3-Rainbow Domination Number of Complete Graphs (`arXiv:2011.08635v1`, Section 3)

This module formalizes Proposition (`prop:Kn`) of Kijung Kim's paper *"On $k$-rainbow domination
in middle graphs"* (`arXiv:2011.08635v1`) inside `namespace Papers.arxiv_2011_08635`,
determining the exact middle $3$-rainbow domination number of every complete graph $K_n$
(`⊤ : SimpleGraph V`) of order $n \ge 2$ under standard Lean axioms:
$$\gamma_{r3}^\star(K_n) = \begin{cases}
  3n / 2 & \text{if } n \text{ is even,} \\
  (3n - 1) / 2 & \text{if } n \text{ is odd.}
\end{cases}$$

For the upper bound, we construct a maximum matching of size $\lfloor n / 2 \rfloor$ on
`⊤ : SimpleGraph (Fin n)`, assign the full color palette `Finset.univ : Finset (Fin 3)` to each
matching edge, and (when $n$ is odd) assign `{0}` to the single unmatched vertex `0`. For the
lower bound, double counting vertex-plus-incident-edge weights
$S(v) = 2 |f(v)| + \sum_{e \ni v} |f(e)|$ shows $2 \omega(f) = \sum_{v \in V} S(v)$ and proves
that at most one vertex can satisfy $S(v) \le 2$ (with $S(v_0) = 2$ and $S(w) \ge 3$ for all
$w \ne v_0$), yielding $2 \omega(f) \ge 3n - 1$ for every middle $3$-rainbow dominating function
$f$ on `⊤ : SimpleGraph V`.

## Main declarations

- `Papers.arxiv_2011_08635.le_middleRainbowDomNumber_top`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_top_fin`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_top`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_top_le`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_top_fin_two`,
  `Papers.arxiv_2011_08635.middleRainbowDomNumber_top_fin_three`,
  `Papers.arxiv_2011_08635.middleRainbowDomNumber_top_fin_four`,
  `Papers.arxiv_2011_08635.middleRainbowDomNumber_top_fin_five`

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 3, Proposition
  `prop:Kn` (lines 775–871).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

/-! ### 1. Matching Construction and Upper Bound on `Fin n` -/

section UpperBound

private def cliqueMatchU (n : ℕ) (m : Fin (n / 2)) : Fin n :=
  ⟨2 * m.1 + n % 2, by omega⟩

private def cliqueMatchV (n : ℕ) (m : Fin (n / 2)) : Fin n :=
  ⟨2 * m.1 + n % 2 + 1, by omega⟩

private lemma cliqueMatchU_ne_cliqueMatchV (n : ℕ) (m : Fin (n / 2)) :
    cliqueMatchU n m ≠ cliqueMatchV n m := by
  intro h
  have hv : (cliqueMatchU n m).1 = (cliqueMatchV n m).1 := congrArg Fin.val h
  dsimp only [cliqueMatchU, cliqueMatchV] at hv
  omega

private def cliqueMatchEdge (n : ℕ) (m : Fin (n / 2)) :
    (⊤ : SimpleGraph (Fin n)).edgeSet :=
  ⟨s(cliqueMatchU n m, cliqueMatchV n m),
    (SimpleGraph.mem_edgeSet (⊤ : SimpleGraph (Fin n))).mpr
      ((SimpleGraph.top_adj _ _).mpr (cliqueMatchU_ne_cliqueMatchV n m))⟩

private lemma cliqueMatchEdge_injective (n : ℕ) :
    Function.Injective (cliqueMatchEdge n) := by
  intro m₁ m₂ h
  have hs : s(cliqueMatchU n m₁, cliqueMatchV n m₁) =
      s(cliqueMatchU n m₂, cliqueMatchV n m₂) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
  · apply Fin.ext
    have hv : (cliqueMatchU n m₁).1 = (cliqueMatchU n m₂).1 := congrArg Fin.val h1
    dsimp only [cliqueMatchU] at hv
    omega
  · exfalso
    have hv : (cliqueMatchU n m₁).1 = (cliqueMatchV n m₂).1 := congrArg Fin.val h1
    dsimp only [cliqueMatchU, cliqueMatchV] at hv
    omega

private lemma exists_mem_cliqueMatchEdge {n : ℕ} {i : Fin n} (hi : n % 2 ≤ i.1) :
    ∃ m : Fin (n / 2), i ∈ (cliqueMatchEdge n m : Sym2 (Fin n)) := by
  let m : Fin (n / 2) := ⟨(i.1 - n % 2) / 2, by omega⟩
  refine ⟨m, ?_⟩
  change i ∈ s(cliqueMatchU n m, cliqueMatchV n m)
  rw [Sym2.mem_iff]
  have hsplit : i.1 = 2 * m.1 + n % 2 ∨ i.1 = 2 * m.1 + n % 2 + 1 := by
    dsimp only [m]
    omega
  rcases hsplit with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

private def cliqueMatchFinset (n : ℕ) : Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
  Finset.univ.image (cliqueMatchEdge n)

private lemma card_cliqueMatchFinset (n : ℕ) :
    (cliqueMatchFinset n).card = n / 2 := by
  rw [cliqueMatchFinset, Finset.card_image_of_injective _ (cliqueMatchEdge_injective n),
    Finset.card_fin]

private def cliqueUpperFun (n : ℕ) :
    Fin n ⊕ (⊤ : SimpleGraph (Fin n)).edgeSet → Finset (Fin 3)
  | Sum.inl i => if n % 2 = 1 ∧ i.1 = 0 then {0} else ∅
  | Sum.inr e => if e ∈ cliqueMatchFinset n then Finset.univ else ∅

private lemma isMiddleRainbowDomFun_cliqueUpperFun (n : ℕ) :
    IsMiddleRainbowDomFun (⊤ : SimpleGraph (Fin n)) 3 (cliqueUpperFun n) := by
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun i hi c ↦ ?_, fun e he c ↦ ?_⟩
  · dsimp only [cliqueUpperFun] at hi
    split_ifs at hi with h
    · exact absurd hi (Finset.singleton_ne_empty 0)
    · have hi_ge : n % 2 ≤ i.1 := by omega
      obtain ⟨m, hm⟩ := exists_mem_cliqueMatchEdge hi_ge
      have hmem : cliqueMatchEdge n m ∈ cliqueMatchFinset n :=
        Finset.mem_image_of_mem _ (Finset.mem_univ m)
      refine ⟨cliqueMatchEdge n m, hm, ?_⟩
      simp [cliqueUpperFun, hmem]
  · dsimp only [cliqueUpperFun] at he
    split_ifs at he with heM
    · exact absurd (he ▸ Finset.mem_univ (0 : Fin 3)) (Finset.notMem_empty 0)
    · rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b :=
        (SimpleGraph.top_adj a b).mp ((SimpleGraph.mem_edgeSet _).mp hs)
      have hw : ∃ w : Fin n, w ∈ s(a, b) ∧ n % 2 ≤ w.1 := by
        by_cases ha0 : a.1 = 0
        · have hb0 : b.1 ≠ 0 := fun hb0 ↦ hab (Fin.ext (ha0.trans hb0.symm))
          exact ⟨b, Sym2.mem_mk_right a b, by omega⟩
        · exact ⟨a, Sym2.mem_mk_left a b, by omega⟩
      obtain ⟨w, hws, hw_ge⟩ := hw
      obtain ⟨m, hm⟩ := exists_mem_cliqueMatchEdge hw_ge
      have he'M : cliqueMatchEdge n m ∈ cliqueMatchFinset n :=
        Finset.mem_image_of_mem _ (Finset.mem_univ m)
      have hne : cliqueMatchEdge n m ≠ ⟨s(a, b), hs⟩ := fun h ↦ heM (h ▸ he'M)
      refine Or.inr ⟨cliqueMatchEdge n m, hne, ⟨w, hws, hm⟩, ?_⟩
      simp [cliqueUpperFun, he'M]

private lemma middleRainbowDomWeight_cliqueUpperFun {n : ℕ} (hn : 2 ≤ n)
    [Fintype (⊤ : SimpleGraph (Fin n)).edgeSet] :
    middleRainbowDomWeight (cliqueUpperFun n) =
      if n % 2 = 0 then (3 * n) / 2 else (3 * n - 1) / 2 := by
  rw [middleRainbowDomWeight_eq_add]
  have hedge :
      ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet, (cliqueUpperFun n (Sum.inr e)).card =
        3 * (n / 2) := by
    have hcongr :
        ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet, (cliqueUpperFun n (Sum.inr e)).card =
          ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
            if e ∈ cliqueMatchFinset n then 3 else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [cliqueUpperFun]
      split_ifs <;> simp
    have hfilt :
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet).filter
            (· ∈ cliqueMatchFinset n) = cliqueMatchFinset n := by
      ext e
      simp
    rw [hcongr, ← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul,
      card_cliqueMatchFinset, mul_comm]
  rw [hedge]
  by_cases hpar : n % 2 = 0
  · have hvert : ∑ i : Fin n, (cliqueUpperFun n (Sum.inl i)).card = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [cliqueUpperFun]
      have hcond : ¬ (n % 2 = 1 ∧ i.1 = 0) := by omega
      simp [hcond]
    simp only [hvert, hpar, ↓reduceIte]
    omega
  · have hmod : n % 2 = 1 := by omega
    let i₀ : Fin n := ⟨0, by omega⟩
    have hvert : ∑ i : Fin n, (cliqueUpperFun n (Sum.inl i)).card = 1 := by
      have hcongr :
          ∑ i : Fin n, (cliqueUpperFun n (Sum.inl i)).card =
            ∑ i : Fin n, if i = i₀ then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [cliqueUpperFun]
        by_cases hi : i = i₀
        · subst hi
          simp [i₀, hmod]
        · have hne0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
          simp [hne0, hi]
      rw [hcongr]
      simp
    simp only [hvert, hpar, ↓reduceIte]
    omega

end UpperBound

/-! ### 2. Double Counting and Lower Bound on `⊤ : SimpleGraph V` -/

section LowerBound

private def incEdgeFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e ↦ v ∈ (e : Sym2 V)

private def vertexEdgeScore {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (f : V ⊕ G.edgeSet → Finset (Fin k)) (v : V) : ℕ :=
  2 * (f (Sum.inl v)).card + ∑ e ∈ incEdgeFinset G v, (f (Sum.inr e)).card

private lemma card_filter_mem_edge_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (e : G.edgeSet) :
    (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card = 2 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp hs)
  have hset : (Finset.univ.filter fun v : V ↦ v ∈ (s(a, b) : Sym2 V)) = {a, b} := by
    ext v
    simp [Sym2.mem_iff]
  rw [hset, Finset.card_pair hab]

private lemma sum_vertexEdgeScore_eq_two_mul_weight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    ∑ v : V, vertexEdgeScore f v = 2 * middleRainbowDomWeight f := by
  dsimp only [vertexEdgeScore]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, middleRainbowDomWeight_eq_add, mul_add]
  congr 1
  have hswap :
      (∑ v : V, ∑ e ∈ incEdgeFinset G v, (f (Sum.inr e)).card) =
        ∑ e : G.edgeSet,
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ (e : Sym2 V)),
            (f (Sum.inr e)).card := by
    simp only [incEdgeFinset, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, card_filter_mem_edge_eq_two e]

private lemma three_le_vertexEdgeScore_of_inl_eq_empty {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {f : V ⊕ G.edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun G 3 f) {v : V} (hv : f (Sum.inl v) = ∅) :
    3 ≤ vertexEdgeScore f v := by
  have hcov :
      (Finset.univ : Finset (Fin 3)) ⊆
        (incEdgeFinset G v).biUnion (fun e ↦ f (Sum.inr e)) := by
    intro c _
    obtain ⟨e, hve, hce⟩ := (isMiddleRainbowDomFun_iff G 3 f).mp hf |>.1 v hv c
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hve⟩, hce⟩
  have hcard : 3 ≤ ∑ e ∈ incEdgeFinset G v, (f (Sum.inr e)).card := by
    calc
      3 = (Finset.univ : Finset (Fin 3)).card := by simp
      _ ≤ ((incEdgeFinset G v).biUnion (fun e ↦ f (Sum.inr e))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ e ∈ incEdgeFinset G v, (f (Sum.inr e)).card := Finset.card_biUnion_le
  dsimp only [vertexEdgeScore]
  omega

private lemma vertexEdgeScore_le_two_imp {V : Type*} [DecidableEq V]
    [Fintype (⊤ : SimpleGraph V).edgeSet]
    {f : V ⊕ (⊤ : SimpleGraph V).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (⊤ : SimpleGraph V) 3 f) {v₀ : V}
    (hv₀ : vertexEdgeScore f v₀ ≤ 2) :
    vertexEdgeScore f v₀ = 2 ∧ ∀ w : V, w ≠ v₀ → 3 ≤ vertexEdgeScore f w := by
  have hne : f (Sum.inl v₀) ≠ ∅ := fun h ↦ by
    have := three_le_vertexEdgeScore_of_inl_eq_empty hf h
    omega
  have hpos : 1 ≤ (f (Sum.inl v₀)).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  dsimp only [vertexEdgeScore] at hv₀
  have hcard_v₀ : (f (Sum.inl v₀)).card = 1 := by omega
  have hsum_zero :
      ∑ e ∈ incEdgeFinset (⊤ : SimpleGraph V) v₀, (f (Sum.inr e)).card = 0 := by omega
  have hinc_empty :
      ∀ e : (⊤ : SimpleGraph V).edgeSet, v₀ ∈ (e : Sym2 V) → f (Sum.inr e) = ∅ := by
    intro e he
    have hmem : e ∈ incEdgeFinset (⊤ : SimpleGraph V) v₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    have hle := Finset.single_le_sum
      (f := fun e' : (⊤ : SimpleGraph V).edgeSet ↦ (f (Sum.inr e')).card)
      (fun _ _ ↦ Nat.zero_le _) hmem
    exact Finset.card_eq_zero.mp (by omega)
  refine ⟨by dsimp only [vertexEdgeScore]; omega, fun w hw ↦ ?_⟩
  by_cases hfw : f (Sum.inl w) = ∅
  · exact three_le_vertexEdgeScore_of_inl_eq_empty hf hfw
  · have hw_pos : 1 ≤ (f (Sum.inl w)).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfw)
    let e₀ : (⊤ : SimpleGraph V).edgeSet :=
      ⟨s(v₀, w), (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj v₀ w).mpr hw.symm)⟩
    have he₀_empty : f (Sum.inr e₀) = ∅ := hinc_empty e₀ (Sym2.mem_mk_left v₀ w)
    have hcov :
        (Finset.univ : Finset (Fin 3)) ⊆
          f (Sum.inl v₀) ∪ f (Sum.inl w) ∪
            (incEdgeFinset (⊤ : SimpleGraph V) w).biUnion (fun e ↦ f (Sum.inr e)) := by
      intro c _
      rcases (isMiddleRainbowDomFun_iff (⊤ : SimpleGraph V) 3 f).mp hf |>.2 e₀ he₀_empty c with
        ⟨u, hue₀, hcu⟩ | ⟨e', _, ⟨u, hue₀, hue'⟩, hce'⟩
      · change u ∈ s(v₀, w) at hue₀
        rw [Sym2.mem_iff] at hue₀
        rcases hue₀ with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hcu)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcu)
      · change u ∈ s(v₀, w) at hue₀
        rw [Sym2.mem_iff] at hue₀
        rcases hue₀ with rfl | rfl
        · exact absurd (hinc_empty e' hue' ▸ hce') (Finset.notMem_empty c)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e', ?_, hce'⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ e', hue'⟩
    have hcov_card :
        3 ≤ (f (Sum.inl v₀)).card + (f (Sum.inl w)).card +
          ∑ e ∈ incEdgeFinset (⊤ : SimpleGraph V) w, (f (Sum.inr e)).card := by
      calc
        3 = (Finset.univ : Finset (Fin 3)).card := by simp
        _ ≤ (f (Sum.inl v₀) ∪ f (Sum.inl w) ∪
              (incEdgeFinset (⊤ : SimpleGraph V) w).biUnion
                (fun e ↦ f (Sum.inr e))).card := Finset.card_le_card hcov
        _ ≤ (f (Sum.inl v₀) ∪ f (Sum.inl w)).card +
              ((incEdgeFinset (⊤ : SimpleGraph V) w).biUnion
                (fun e ↦ f (Sum.inr e))).card := Finset.card_union_le _ _
        _ ≤ (f (Sum.inl v₀)).card + (f (Sum.inl w)).card +
              ∑ e ∈ incEdgeFinset (⊤ : SimpleGraph V) w, (f (Sum.inr e)).card :=
            Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
    dsimp only [vertexEdgeScore]
    omega

private lemma three_mul_card_sub_one_le_two_mul_weight {V : Type*} [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet]
    {f : V ⊕ (⊤ : SimpleGraph V).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (⊤ : SimpleGraph V) 3 f) :
    3 * Fintype.card V - 1 ≤ 2 * middleRainbowDomWeight f := by
  classical
  rw [← sum_vertexEdgeScore_eq_two_mul_weight f]
  by_cases hex : ∃ v₀ : V, vertexEdgeScore f v₀ ≤ 2
  · obtain ⟨v₀, hv₀⟩ := hex
    obtain ⟨hv₀_eq, hrest⟩ := vertexEdgeScore_le_two_imp hf hv₀
    have hsplit := (Finset.add_sum_erase Finset.univ (vertexEdgeScore f)
      (Finset.mem_univ v₀)).symm
    have herase_le :
        3 * (Fintype.card V - 1) ≤
          ∑ w ∈ Finset.univ.erase v₀, vertexEdgeScore f w := by
      calc
        3 * (Fintype.card V - 1)
          = (Finset.univ.erase v₀).card * 3 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, mul_comm]
        _ = ∑ _w ∈ Finset.univ.erase v₀, 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ Finset.univ.erase v₀, vertexEdgeScore f w :=
            Finset.sum_le_sum fun w hw ↦ hrest w (Finset.ne_of_mem_erase hw)
    have hpos_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  · push Not at hex
    have hall : 3 * Fintype.card V ≤ ∑ v : V, vertexEdgeScore f v := by
      calc
        3 * Fintype.card V = ∑ _v : V, 3 := by simp [mul_comm]
        _ ≤ ∑ v : V, vertexEdgeScore f v :=
            Finset.sum_le_sum fun v _ ↦ by
              have := hex v
              omega
    omega

/-- Lower bound in Proposition (`prop:Kn`): for every finite vertex type `V`, the middle
$3$-rainbow domination number of the complete graph `⊤ : SimpleGraph V` is at least `3 * |V| / 2`
when `|V|` is even and `(3 * |V| - 1) / 2` when `|V|` is odd. -/
theorem le_middleRainbowDomNumber_top {V : Type*} [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] :
    (if Fintype.card V % 2 = 0 then (3 * Fintype.card V) / 2
     else (3 * Fintype.card V - 1) / 2) ≤
      middleRainbowDomNumber (⊤ : SimpleGraph V) 3 := by
  obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq (⊤ : SimpleGraph V) 3
  have h2 := three_mul_card_sub_one_le_two_mul_weight hf
  rw [hw] at h2
  split_ifs <;> omega

end LowerBound

/-! ### 3. Exact Formula for Complete Graphs (`prop:Kn`) -/

section MainResults

/-- Exact middle $3$-rainbow domination number of `⊤ : SimpleGraph (Fin n)` for $n \ge 2$. -/
theorem middleRainbowDomNumber_top_fin {n : ℕ} (hn : 2 ≤ n)
    [Fintype (⊤ : SimpleGraph (Fin n)).edgeSet] :
    middleRainbowDomNumber (⊤ : SimpleGraph (Fin n)) 3 =
      if n % 2 = 0 then (3 * n) / 2 else (3 * n - 1) / 2 := by
  apply le_antisymm
  · exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun
      (isMiddleRainbowDomFun_cliqueUpperFun n)).trans_eq
        (middleRainbowDomWeight_cliqueUpperFun hn)
  · simpa [Fintype.card_fin] using le_middleRainbowDomNumber_top (V := Fin n)

/-- Proposition (`prop:Kn`): for every complete graph $K_n$ (`⊤ : SimpleGraph V`) of order
$n \ge 2$, $\gamma_{r3}^\star(K_n) = 3n / 2$ if $n$ is even and $(3n - 1) / 2$ if $n$ is odd. -/
theorem middleRainbowDomNumber_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    [Fintype (⊤ : SimpleGraph V).edgeSet] :
    middleRainbowDomNumber (⊤ : SimpleGraph V) 3 =
      if Fintype.card V % 2 = 0 then (3 * Fintype.card V) / 2
      else (3 * Fintype.card V - 1) / 2 := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        simp [eV.injective.eq_iff] }
  rw [Iso.middleRainbowDomNumber_eq iso 3]
  exact middleRainbowDomNumber_top_fin hV

/-- Matching upper bound in Proposition (`prop:Kn`) for complete graphs of order $n \ge 2$. -/
theorem middleRainbowDomNumber_top_le {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    [Fintype (⊤ : SimpleGraph V).edgeSet] :
    middleRainbowDomNumber (⊤ : SimpleGraph V) 3 ≤
      if Fintype.card V % 2 = 0 then (3 * Fintype.card V) / 2
      else (3 * Fintype.card V - 1) / 2 :=
  (middleRainbowDomNumber_top hV).le

/-- Explicit evaluation on $K_2$: $\gamma_{r3}^\star(K_2) = 3$. -/
theorem middleRainbowDomNumber_top_fin_two :
    middleRainbowDomNumber (⊤ : SimpleGraph (Fin 2)) 3 = 3 := by
  simpa using middleRainbowDomNumber_top_fin (n := 2) (by decide)

/-- Explicit evaluation on $K_3$: $\gamma_{r3}^\star(K_3) = 4$. -/
theorem middleRainbowDomNumber_top_fin_three :
    middleRainbowDomNumber (⊤ : SimpleGraph (Fin 3)) 3 = 4 := by
  simpa using middleRainbowDomNumber_top_fin (n := 3) (by decide)

/-- Explicit evaluation on $K_4$: $\gamma_{r3}^\star(K_4) = 6$. -/
theorem middleRainbowDomNumber_top_fin_four :
    middleRainbowDomNumber (⊤ : SimpleGraph (Fin 4)) 3 = 6 := by
  simpa using middleRainbowDomNumber_top_fin (n := 4) (by decide)

/-- Explicit evaluation on $K_5$: $\gamma_{r3}^\star(K_5) = 7$. -/
theorem middleRainbowDomNumber_top_fin_five :
    middleRainbowDomNumber (⊤ : SimpleGraph (Fin 5)) 3 = 7 := by
  simpa using middleRainbowDomNumber_top_fin (n := 5) (by decide)

end MainResults

end Papers.arxiv_2011_08635

end
