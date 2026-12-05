module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2011_11706.EdgeSamplingBase

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Analysis of Color-Based Edge Sampling (`lem:Sample`)

This module proves the probabilistic guarantees for `Sample_{b, 2, r}` (`EdgeSamplingBase.lean`)
from Section 3.2 of Hossein Jowhari, *An Estimator for Matching Size in Low Arboricity Graphs
with Two Applications* (`arXiv:2011.11706`, `main.tex:1026-1033`, citing Chitnis et al.,
SODA 2016):

* When `m(G) ≤ k`, `Sample_{100k, 2, r}` with `r = c * Nat.clog 2 (2 * k) + 1 = O(log k)`
  contains a matching of size `m(G)` with probability at least `1 - 1 / k ^ c`.
* With only `r = 3` constant trials and any valid color-class edge selector, `Sample_{100k, 2, 3}`
  already contains a matching of size at least `(3 / 4) * m(G)` with probability at least `7 / 8`.

## Main results

* `Papers.arxiv_2011_11706.sampleWithSelector_exact_prob_bound`: coloring-level failure bound
  `≤ 2 * k * (1 / 4) ^ r` for every valid selector.
* `Papers.arxiv_2011_11706.samplePMF_contains_max_matching`: Lemma `lem:Sample`
  (`main.tex:1026-1033`).
* `Papers.arxiv_2011_11706.sampleWithSelector_three_trials_approx`: constant-trial (`r = 3`)
  `(3 / 4)`-approximate matching guarantee with probability at least `7 / 8`.
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph Cslib.Probability.PMF

section EdgeSampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-coordinate collision probability: for `x ≠ y`, the fraction of colorings
`c : V → Fin b` with `c x = c y` is `1 / b`. -/
private lemma card_colorings_eq_at {b : ℕ} [NeZero b] {x y : V} (hxy : x ≠ y) :
    ((Finset.univ.filter fun c : V → Fin b ↦ c x = c y).card : ℝ) /
      (Fintype.card (V → Fin b) : ℝ) = 1 / (b : ℝ) := by
  classical
  let e : {c : V → Fin b // c x = c y} ≃ ({v : V // v ≠ x} → Fin b) :=
    { toFun := fun ⟨c, _⟩ v ↦ c v.1
      invFun := fun f ↦
        ⟨fun v ↦ if hv : v = x then f ⟨y, hxy.symm⟩ else f ⟨v, hv⟩, by simp [hxy.symm]⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        apply Subtype.ext
        funext v
        by_cases hv : v = x
        · subst hv; simpa using hc.symm
        · simp [hv]
      right_inv := fun f ↦ by
        funext ⟨v, hv⟩
        simp [hv] }
  have h1 : (Finset.univ.filter fun c : V → Fin b ↦ c x = c y).card =
      Fintype.card {c : V → Fin b // c x = c y} := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hpow : (b : ℝ) ^ Fintype.card V = (b : ℝ) ^ (Fintype.card V - 1) * (b : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  rw [Nat.cast_pow, Nat.cast_pow, hpow]
  field_simp

/-- Union bound over a finite list of forbidden vertex pairs `x ≠ y`. -/
private lemma card_colorings_exists_eq_le {b : ℕ} [NeZero b] (P : Finset (V × V))
    (hP : ∀ p ∈ P, p.1 ≠ p.2) :
    ((Finset.univ.filter fun c : V → Fin b ↦ ∃ p ∈ P, c p.1 = c p.2).card : ℝ) /
      (Fintype.card (V → Fin b) : ℝ) ≤ (P.card : ℝ) / (b : ℝ) := by
  classical
  have hsub : (Finset.univ.filter fun c : V → Fin b ↦ ∃ p ∈ P, c p.1 = c p.2) ⊆
      P.biUnion fun p ↦ Finset.univ.filter fun c : V → Fin b ↦ c p.1 = c p.2 := by
    intro c hc
    obtain ⟨p, hp, hcp⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩⟩
  have hcard : ((Finset.univ.filter fun c : V → Fin b ↦ ∃ p ∈ P, c p.1 = c p.2).card : ℝ) ≤
      ∑ p ∈ P, ((Finset.univ.filter fun c : V → Fin b ↦ c p.1 = c p.2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have htot_pos : (0 : ℝ) < (Fintype.card (V → Fin b) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ((Finset.univ.filter fun c : V → Fin b ↦ ∃ p ∈ P, c p.1 = c p.2).card : ℝ) /
        (Fintype.card (V → Fin b) : ℝ)
        ≤ (∑ p ∈ P, ((Finset.univ.filter fun c : V → Fin b ↦ c p.1 = c p.2).card : ℝ)) /
            (Fintype.card (V → Fin b) : ℝ) := div_le_div_of_nonneg_right hcard htot_pos.le
    _ = ∑ p ∈ P, ((Finset.univ.filter fun c : V → Fin b ↦ c p.1 = c p.2).card : ℝ) /
          (Fintype.card (V → Fin b) : ℝ) := Finset.sum_div _ _ _
    _ = ∑ _ ∈ P, (1 / (b : ℝ)) := Finset.sum_congr rfl fun p hp ↦ card_colorings_eq_at (hP p hp)
    _ = (P.card : ℝ) / (b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Single-trial coloring event guaranteeing that a light edge `e = s(u, v)` is the unique edge
in its color class `E_{c(u), c(v)}`. -/
private def LightGoodColoring (G : SimpleGraph V) [DecidableRel G.Adj] (M : G.Subgraph)
    {b : ℕ} (c : V → Fin b) (u v : V) : Prop :=
  c u ≠ c v ∧
    (∀ w ∈ M.verts, w ≠ u → w ≠ v → c w ≠ c u ∧ c w ≠ c v) ∧
    (∀ w ∈ G.neighborFinset u, w ≠ v → c w ≠ c v) ∧
    (∀ w ∈ G.neighborFinset v, w ≠ u → c w ≠ c u)

/-- Under `LightGoodColoring`, `s(u, v)` is the unique edge in `colorClassEdges G c {c u, c v}`,
so every valid selector includes `s(u, v)` in `sampleOneWithSelector`. -/
private lemma mem_sampleOne_of_lightGood (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    {b : ℕ} (c : V → Fin b)
    (sel : ∀ K : Finset (Fin b), (colorClassEdges G c K).Nonempty → Sym2 V)
    (hsel : ∀ K h, sel K h ∈ colorClassEdges G c K)
    {u v : V} (huv : G.Adj u v) (hgood : LightGoodColoring G M c u v) :
    s(u, v) ∈ sampleOneWithSelector G c sel := by
  classical
  obtain ⟨hcuv, hC, hNu, hNv⟩ := hgood
  let K : Finset (Fin b) := {c u, c v}
  have hKcard : K.card = 2 := Finset.card_pair hcuv
  have hKmem : K ∈ (Finset.univ : Finset (Fin b)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hKcard⟩
  have huv_in : s(u, v) ∈ colorClassEdges G c K :=
    (mem_colorClassEdges_iff G c K _).mpr ⟨mem_edgeFinset.mpr huv, by simp [K]⟩
  have huniq : colorClassEdges G c K = {s(u, v)} := by
    ext e
    simp only [Finset.mem_singleton]
    refine ⟨fun he ↦ ?_, fun h ↦ h ▸ huv_in⟩
    obtain ⟨heG, hcol⟩ := (mem_colorClassEdges_iff G c K e).mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp heG
      simp only [edgeColors_mk, K] at hcol
      have hcol_cases : (c x = c u ∧ c y = c v) ∨ (c x = c v ∧ c y = c u) := by
        have hx : c x ∈ ({c u, c v} : Finset (Fin b)) := hcol ▸ Finset.mem_insert_self _ _
        have hy : c y ∈ ({c u, c v} : Finset (Fin b)) :=
          hcol ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hcu : c u ∈ ({c x, c y} : Finset (Fin b)) := hcol.symm ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hcu
        rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
        · exfalso; rw [hx1, hy1] at hcol
          have : c v ∈ ({c u, c u} : Finset (Fin b)) :=
            hcol.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact hcuv (this.elim Eq.symm Eq.symm)
        · exact Or.inl ⟨hx1, hy2⟩
        · exact Or.inr ⟨hx2, hy1⟩
        · exfalso
          rcases hcu with h1 | h2
          · exact hcuv (h1.trans hx2)
          · exact hcuv (h2.trans hy2)
      have hcov : x ∈ M.verts ∨ y ∈ M.verts := by
        by_contra h
        push Not at h
        exact not_adj_of_notMem_max_matching hM hmax hxy h.1 h.2
      have hhit : x = u ∨ x = v ∨ y = u ∨ y = v := by
        by_contra hnone
        push Not at hnone
        obtain ⟨hxu, hxv, hyu, hyv⟩ := hnone
        rcases hcov with hxM | hyM
        · have hxne := hC x hxM hxu hxv
          rcases hcol_cases with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxne.1 h1
          · exact hxne.2 h1
        · have hyne := hC y hyM hyu hyv
          rcases hcol_cases with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hyne.2 h2
          · exact hyne.1 h2
      rcases hhit with rfl | rfl | rfl | rfl
      · rcases hcol_cases with ⟨_, h2⟩ | ⟨h1, _⟩
        · by_contra hne
          have hyv : y ≠ v := fun h ↦ hne (h ▸ rfl)
          exact hNu y ((mem_neighborFinset G x y).mpr hxy) hyv h2
        · exact False.elim (hcuv h1)
      · rcases hcol_cases with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (hcuv h1.symm)
        · by_contra hne
          have hyu : y ≠ u := fun h ↦ hne (h ▸ Sym2.eq_swap)
          exact hNv y ((mem_neighborFinset G x y).mpr hxy) hyu h2
      · rcases hcol_cases with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact False.elim (hcuv h2)
        · by_contra hne
          have hxv : x ≠ v := fun h ↦ hne (h ▸ Sym2.eq_swap)
          exact hNu x ((mem_neighborFinset G y x).mpr hxy.symm) hxv h1
      · rcases hcol_cases with ⟨h1, _⟩ | ⟨_, h2⟩
        · by_contra hne
          have hxu : x ≠ u := fun h ↦ hne (h ▸ rfl)
          exact hNv x ((mem_neighborFinset G y x).mpr hxy.symm) hxu h1
        · exact False.elim (hcuv h2.symm)
  have hne : (colorClassEdges G c K).Nonempty := ⟨s(u, v), huv_in⟩
  have hsel_eq : sel K hne = s(u, v) := by
    have hmem := hsel K hne
    rw [huniq, Finset.mem_singleton] at hmem
    exact hmem
  exact (mem_sampleOneWithSelector_iff G c sel _).mpr ⟨K, hKmem, hne, hsel_eq.symm⟩

/-- Single-trial failure probability of a light edge is at most `1 / 4` for `b = 100 * k` and
`T = 10 * k`. -/
private lemma lightGood_fail_prob_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) {k : ℕ} (hk : 1 ≤ k)
    (hm : M.edgeSet.ncard ≤ k) {u v : V} (huv : u ≠ v)
    (hdu : G.degree u < 10 * k) (hdv : G.degree v < 10 * k) :
    let _ : NeZero (100 * k) := ⟨by omega⟩
    ((uniformOfFintype (V → Fin (100 * k))).toOuterMeasure
      {c | ¬LightGoodColoring G M c u v}).toReal ≤ 1 / 4 := by
  classical
  intro _
  rw [uniformOfFintype_prob_eq]
  let C : Finset V := M.verts.toFinset
  let P1 : Finset (V × V) := {(u, v)}
  let P2 : Finset (V × V) := ((C.erase u).erase v).image fun w ↦ (w, u)
  let P3 : Finset (V × V) := ((C.erase u).erase v).image fun w ↦ (w, v)
  let P4 : Finset (V × V) := ((G.neighborFinset u).erase v).image fun w ↦ (w, v)
  let P5 : Finset (V × V) := ((G.neighborFinset v).erase u).image fun w ↦ (w, u)
  let P : Finset (V × V) := P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5
  have hP_ne : ∀ p ∈ P, p.1 ≠ p.2 := by
    intro p hp
    simp only [P, Finset.mem_union, P1, P2, P3, P4, P5, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_erase] at hp
    rcases hp with (((rfl | ⟨w, ⟨_, hwu, _⟩, rfl⟩) | ⟨w, ⟨hwv, _, _⟩, rfl⟩) |
      ⟨w, ⟨hwv, _⟩, rfl⟩) | ⟨w, ⟨hwu, _⟩, rfl⟩
    · exact huv
    · exact hwu
    · exact hwv
    · exact hwv
    · exact hwu
  have hsub : (Finset.univ.filter fun c : V → Fin (100 * k) ↦ ¬LightGoodColoring G M c u v) ⊆
      Finset.univ.filter fun c : V → Fin (100 * k) ↦ ∃ p ∈ P, c p.1 = c p.2 := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hnot : ¬LightGoodColoring G M c u v := (Finset.mem_filter.mp hc).2
    by_cases h1 : c u ≠ c v
    · by_cases h2 : ∀ w ∈ M.verts, w ≠ u → w ≠ v → c w ≠ c u ∧ c w ≠ c v
      · by_cases h3 : ∀ w ∈ G.neighborFinset u, w ≠ v → c w ≠ c v
        · have h4 : ¬∀ w ∈ G.neighborFinset v, w ≠ u → c w ≠ c u :=
            fun h4 ↦ hnot ⟨h1, h2, h3, h4⟩
          push Not at h4
          obtain ⟨w, hwv, hwu, hcw⟩ := h4
          exact ⟨(w, u), Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwu, hwv⟩, rfl⟩), hcw⟩
        · push Not at h3
          obtain ⟨w, hwu, hwv, hcw⟩ := h3
          exact ⟨(w, v), Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwv, hwu⟩, rfl⟩)), hcw⟩
      · push Not at h2
        obtain ⟨w, hwM, hwu, hwv, hcw⟩ := h2
        have hwC : w ∈ (C.erase u).erase v :=
          Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Set.mem_toFinset.mpr hwM⟩⟩
        by_cases hcu : c w = c u
        · exact ⟨(w, u), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨w, hwC, rfl⟩)))), hcu⟩
        · exact ⟨(w, v), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwC, rfl⟩))), hcw hcu⟩
    · push Not at h1
      exact ⟨(u, v), by simp [P, P1], h1⟩
  have hcard_P : P.card ≤ 24 * k + 1 := by
    have hC_card : C.card ≤ 2 * k := by
      have h1 := isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM
      have h2 : C.card = M.verts.ncard := by
        rw [← Set.ncard_coe_finset C, Set.coe_toFinset]
      omega
    have h1 : P1.card = 1 := Finset.card_singleton _
    have h2 : P2.card ≤ 2 * k :=
      Finset.card_image_le.trans ((Finset.card_erase_le.trans Finset.card_erase_le).trans hC_card)
    have h3 : P3.card ≤ 2 * k :=
      Finset.card_image_le.trans ((Finset.card_erase_le.trans Finset.card_erase_le).trans hC_card)
    have h4 : P4.card ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_image_le.trans Finset.card_erase_le
    have h5 : P5.card ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_image_le.trans Finset.card_erase_le
    have hu : P.card ≤ P1.card + P2.card + P3.card + P4.card + P5.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _)) _)
    omega
  have htot_pos : (0 : ℝ) < (Fintype.card (V → Fin (100 * k)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hstep := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
    htot_pos.le).trans (card_colorings_exists_eq_le P hP_ne)
  refine hstep.trans ?_
  have hPr : (P.card : ℝ) ≤ 24 * (k : ℝ) + 1 := by exact_mod_cast hcard_P
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  push_cast
  linarith

/-- Single-trial coloring event guaranteeing that a heavy vertex `u ∈ V(M)` with neighbor subset
`W ⊆ N(u) \ V(M)` receives at least `2 * k` sampled incident edges. -/
private def HeavyGoodColoring {G : SimpleGraph V} (M : G.Subgraph) {b : ℕ} (c : V → Fin b) (u : V)
    (W : Finset V) (k : ℕ) : Prop :=
  (∀ w ∈ M.verts, w ≠ u → c w ≠ c u) ∧ 2 * k ≤ (c '' (W : Set V) \ c '' M.verts).ncard

/-- Under `HeavyGoodColoring`, every valid selector gives `u` degree at least `2 * k` in
`sampleOneWithSelector`. -/
private lemma deg_sampleOne_of_heavyGood (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) (hmax : M.edgeSet.ncard = matchingSize G)
    {b k : ℕ} (c : V → Fin b)
    (sel : ∀ K : Finset (Fin b), (colorClassEdges G c K).Nonempty → Sym2 V)
    (hsel : ∀ K h, sel K h ∈ colorClassEdges G c K)
    {u : V} (huM : u ∈ M.verts) {W : Finset V} (hW : ∀ w ∈ W, G.Adj u w)
    (hgood : HeavyGoodColoring M c u W k) :
    2 * k ≤ ((sampleOneWithSelector G c sel).filter fun e ↦ u ∈ e).card := by
  classical
  obtain ⟨huniq_u, hcard_col⟩ := hgood
  let A : Finset (Fin b) := W.image c \ M.verts.toFinset.image c
  have hA_card : 2 * k ≤ A.card := by
    rw [← Set.ncard_coe_finset]
    convert hcard_col using 2
    ext j
    simp [A]
  have hmap : ∀ j ∈ A,
      ∃ e ∈ (sampleOneWithSelector G c sel).filter (fun e ↦ u ∈ e),
        edgeColors c e = {c u, j} := by
    intro j hj
    obtain ⟨hjW, hjC⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨w, hwW, hcw⟩ := Finset.mem_image.mp hjW
    have hjne : j ≠ c u := fun h ↦ hjC (Finset.mem_image.mpr
      ⟨u, Set.mem_toFinset.mpr huM, h.symm⟩)
    let K : Finset (Fin b) := {c u, j}
    have hKcard : K.card = 2 := Finset.card_pair hjne.symm
    have hKmem : K ∈ (Finset.univ : Finset (Fin b)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hKcard⟩
    have hne : (colorClassEdges G c K).Nonempty :=
      ⟨s(u, w), (mem_colorClassEdges_iff G c K _).mpr
        ⟨mem_edgeFinset.mpr (hW w hwW), by simp [K, hcw]⟩⟩
    let e := sel K hne
    have he_in : e ∈ colorClassEdges G c K := hsel K hne
    have he_samp : e ∈ sampleOneWithSelector G c sel :=
      (mem_sampleOneWithSelector_iff G c sel e).mpr ⟨K, hKmem, hne, rfl⟩
    have hu_in_e : u ∈ e := by
      obtain ⟨heG, hcol⟩ := (mem_colorClassEdges_iff G c K e).mp he_in
      revert heG hcol
      refine Sym2.ind (fun x y heG hcol ↦ ?_) e
      have hxy : G.Adj x y := mem_edgeFinset.mp heG
      have hcov : x ∈ M.verts ∨ y ∈ M.verts := by
        by_contra h
        push Not at h
        exact not_adj_of_notMem_max_matching hM hmax hxy h.1 h.2
      have hmem_col : ∀ z ∈ s(x, y), c z = c u ∨ c z = j := by
        intro z hz
        have hcz : c z ∈ K := by
          rw [← hcol, edgeColors_mk]
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simpa [K] using hcz
      rcases hcov with hxM | hyM
      · rcases hmem_col x (Sym2.mem_mk_left x y) with hcx | hcx
        · by_contra hnu
          exact huniq_u x hxM (fun h ↦ hnu (h ▸ Sym2.mem_mk_left x y)) hcx
        · exact False.elim (hjC (Finset.mem_image.mpr ⟨x, Set.mem_toFinset.mpr hxM, hcx⟩))
      · rcases hmem_col y (Sym2.mem_mk_right x y) with hcy | hcy
        · by_contra hnu
          exact huniq_u y hyM (fun h ↦ hnu (h ▸ Sym2.mem_mk_right x y)) hcy
        · exact False.elim (hjC (Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hyM, hcy⟩))
    exact ⟨e, Finset.mem_filter.mpr ⟨he_samp, hu_in_e⟩,
      ((mem_colorClassEdges_iff G c K e).mp he_in).2⟩
  let f : A → ↥((sampleOneWithSelector G c sel).filter fun e ↦ u ∈ e) := fun ⟨j, hj⟩ ↦
    ⟨Classical.choose (hmap j hj), (Classical.choose_spec (hmap j hj)).1⟩
  have hf : Function.Injective f := by
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
    have h1 : edgeColors c (f ⟨j₁, hj₁⟩).1 = {c u, j₁} := (Classical.choose_spec (hmap j₁ hj₁)).2
    have h2 : edgeColors c (f ⟨j₂, hj₂⟩).1 = {c u, j₂} := (Classical.choose_spec (hmap j₂ hj₂)).2
    have hpair : ({c u, j₁} : Finset (Fin b)) = {c u, j₂} := by
      rw [← h1, ← h2, congrArg Subtype.val heq]
    have hj₁_ne : j₁ ≠ c u := fun h ↦
      (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_image.mpr ⟨u, Set.mem_toFinset.mpr huM, h.symm⟩)
    have hj₁_in : j₁ ∈ ({c u, j₂} : Finset (Fin b)) := by
      rw [← hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁_in
    exact Subtype.ext (hj₁_in.resolve_left hj₁_ne)
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_coe] at hle
  exact hA_card.trans hle

/-- Single-trial failure probability of a heavy vertex `u` (with `W ⊆ N(u) \ V(M)` of size
`8 * k`) is at most `1 / 4` for `b = 100 * k`. -/
private lemma heavyGood_fail_prob_le {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {k : ℕ} (hk : 1 ≤ k) (hm : M.edgeSet.ncard ≤ k) {u : V} {W : Finset V}
    (hWcard : W.card = 8 * k) (hWdisj : ∀ w ∈ W, w ∉ M.verts) :
    let _ : NeZero (100 * k) := ⟨by omega⟩
    ((uniformOfFintype (V → Fin (100 * k))).toOuterMeasure
      {c | ¬HeavyGoodColoring M c u W k}).toReal ≤ 1 / 4 := by
  classical
  intro _
  let b := 100 * k
  let C : Finset V := M.verts.toFinset
  have hC_card : C.card ≤ 2 * k := by
    have h1 := isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM
    have h2 : C.card = M.verts.ncard := by
      rw [← Set.ncard_coe_finset C, Set.coe_toFinset]
    omega
  have hprob_E1 :
      ((Finset.univ.filter fun c : V → Fin b ↦ ∃ w ∈ C.erase u, c w = c u).card : ℝ) /
        (Fintype.card (V → Fin b) : ℝ) ≤ (2 * (k : ℝ)) / (b : ℝ) := by
    let P : Finset (V × V) := (C.erase u).image fun w ↦ (w, u)
    have hP_ne : ∀ p ∈ P, p.1 ≠ p.2 := by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_erase.mp hw).1
    have hfilt : (Finset.univ.filter fun c : V → Fin b ↦ ∃ w ∈ C.erase u, c w = c u) =
        Finset.univ.filter fun c : V → Fin b ↦ ∃ p ∈ P, c p.1 = c p.2 := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨(w, u), ⟨w, hw, rfl⟩, h⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩
    rw [hfilt]
    refine (card_colorings_exists_eq_le P hP_ne).trans ?_
    have hPcard : P.card ≤ 2 * k :=
      (Finset.card_image_le).trans (Finset.card_erase_le.trans hC_card)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hPcard) hb_pos.le
  obtain ⟨eW⟩ : Nonempty (Fin (8 * k) ≃ W) := by
    have : Fintype.card (Fin (8 * k)) = Fintype.card W := by simp [hWcard]
    exact ⟨Fintype.equivOfCardEq this⟩
  let wseq : Fin (8 * k) → V := fun i ↦ (eW i).1
  have hwseq_inj : Function.Injective wseq := Subtype.val_injective.comp eW.injective
  have hwseq_mem : ∀ i, wseq i ∈ W := fun i ↦ (eW i).2
  let badInd (i : Fin (8 * k)) (c : V → Fin b) : ℝ :=
    if c (wseq i) ∈ C.image c ∨ ∃ j : Fin (8 * k), j < i ∧ c (wseq j) = c (wseq i) then 1 else 0
  let totalBad (c : V → Fin b) : ℝ := ∑ i : Fin (8 * k), badInd i c
  have hbad_rel : ∀ c : V → Fin b,
      (W.image c \ C.image c).card < 2 * k → (6 * (k : ℝ)) ≤ totalBad c := by
    intro c hlt
    let goodIdx : Finset (Fin (8 * k)) := Finset.univ.filter fun i ↦ badInd i c = 0
    have hgood_inj : Set.InjOn (fun i ↦ c (wseq i)) (goodIdx : Set (Fin (8 * k))) := by
      intro i hi j hj heq
      by_contra hne
      have hi0 : badInd i c = 0 := (Finset.mem_filter.mp hi).2
      have hj0 : badInd j c = 0 := (Finset.mem_filter.mp hj).2
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hbad1 : badInd j c = 1 := ite_eq_left (Or.inr ⟨i, hlt', heq⟩)
        linarith
      · have hbad1 : badInd i c = 1 := ite_eq_left (Or.inr ⟨j, hgt', heq.symm⟩)
        linarith
    have hgood_sub : goodIdx.image (fun i ↦ c (wseq i)) ⊆ W.image c \ C.image c := by
      intro col hcol
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcol
      have hi0 : badInd i c = 0 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨wseq i, hwseq_mem i, rfl⟩, fun hmem ↦ ?_⟩
      have hbad1 : badInd i c = 1 := ite_eq_left (Or.inl hmem)
      linarith
    have hgood_card : goodIdx.card < 2 * k := by
      have h1 := Finset.card_le_card hgood_sub
      rw [Finset.card_image_of_injOn hgood_inj] at h1
      omega
    have hbad_card : (Finset.univ.filter fun i : Fin (8 * k) ↦ badInd i c = 1).card =
        8 * k - goodIdx.card := by
      have hcomp : (Finset.univ.filter fun i : Fin (8 * k) ↦ badInd i c = 1) =
          Finset.univ.filter fun i : Fin (8 * k) ↦ ¬badInd i c = 0 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, badInd]
        split_ifs <;> norm_num
      rw [hcomp]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : Fin (8 * k) ↦ badInd i c = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      change goodIdx.card + (Finset.univ.filter fun i : Fin (8 * k) ↦ ¬badInd i c = 0).card =
        8 * k at hsum
      omega
    have htot_eq : totalBad c = ((8 * k - goodIdx.card : ℕ) : ℝ) := by
      simp only [totalBad, ← hbad_card]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [badInd]
      split_ifs <;> simp_all
    rw [htot_eq]
    have hnat : 6 * k ≤ 8 * k - goodIdx.card := by omega
    exact_mod_cast hnat
  have hE_bad :
      (∑ c : V → Fin b, totalBad c) / (Fintype.card (V → Fin b) : ℝ) ≤
        (8 * (k : ℝ)) * (10 * (k : ℝ)) / (b : ℝ) := by
    simp only [totalBad]
    rw [Finset.sum_comm, Finset.sum_div]
    have heach : ∀ i : Fin (8 * k),
        (∑ c : V → Fin b, badInd i c) / (Fintype.card (V → Fin b) : ℝ) ≤
          (10 * (k : ℝ)) / (b : ℝ) := by
      intro i
      let P_i : Finset (V × V) :=
        (C.image fun v ↦ (wseq i, v)) ∪
          ((Finset.univ.filter fun j : Fin (8 * k) ↦ j < i).image fun j ↦ (wseq i, wseq j))
      have hPi_ne : ∀ p ∈ P_i, p.1 ≠ p.2 := by
        intro p hp
        rcases Finset.mem_union.mp hp with h1 | h2
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
          intro heq
          dsimp only at heq
          exact hWdisj (wseq i) (hwseq_mem i) (heq ▸ Set.mem_toFinset.mp hv)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
          have hji : j < i := (Finset.mem_filter.mp hj).2
          intro heq
          dsimp only at heq
          exact ne_of_gt hji (hwseq_inj heq)
      have hsum_eq : ∑ c : V → Fin b, badInd i c =
          ((Finset.univ.filter fun c : V → Fin b ↦ ∃ p ∈ P_i, c p.1 = c p.2).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hiff : (c (wseq i) ∈ C.image c ∨ ∃ j : Fin (8 * k), j < i ∧ c (wseq j) = c (wseq i)) ↔
            ∃ p ∈ P_i, c p.1 = c p.2 := by
          constructor
          · rintro (hmem | ⟨j, hji, heq⟩)
            · obtain ⟨v, hv, hcv⟩ := Finset.mem_image.mp hmem
              exact ⟨(wseq i, v), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩),
                hcv.symm⟩
            · exact ⟨(wseq i, wseq j), Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩),
                heq.symm⟩
          · rintro ⟨p, hp, hcp⟩
            rcases Finset.mem_union.mp hp with h1 | h2
            · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
              exact Or.inl (Finset.mem_image.mpr ⟨v, hv, hcp.symm⟩)
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
              exact Or.inr ⟨j, (Finset.mem_filter.mp hj).2, hcp.symm⟩
        dsimp only [badInd]
        by_cases h : c (wseq i) ∈ C.image c ∨ ∃ j : Fin (8 * k), j < i ∧ c (wseq j) = c (wseq i)
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Nat.cast_one]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), Nat.cast_zero]
      rw [hsum_eq]
      refine (card_colorings_exists_eq_le P_i hPi_ne).trans ?_
      have hPi_card : P_i.card ≤ 10 * k := by
        have h1 : (C.image fun v ↦ (wseq i, v)).card ≤ 2 * k :=
          Finset.card_image_le.trans hC_card
        have h2 : ((Finset.univ.filter fun j : Fin (8 * k) ↦ j < i).image
            fun j ↦ (wseq i, wseq j)).card ≤ 8 * k :=
          Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp))
        exact (Finset.card_union_le _ _).trans (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hPi_card) hb_pos.le
    calc
      ∑ i : Fin (8 * k), (∑ c : V → Fin b, badInd i c) / (Fintype.card (V → Fin b) : ℝ)
          ≤ ∑ _ : Fin (8 * k), (10 * (k : ℝ)) / (b : ℝ) := Finset.sum_le_sum fun i _ ↦ heach i
      _ = (8 * (k : ℝ)) * (10 * (k : ℝ)) / (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat]
          ring
  have hprob_E2 :
      ((Finset.univ.filter fun c : V → Fin b ↦ (W.image c \ C.image c).card < 2 * k).card : ℝ) /
        (Fintype.card (V → Fin b) : ℝ) ≤
        (8 * (k : ℝ)) * (10 * (k : ℝ)) / ((b : ℝ) * (6 * (k : ℝ))) := by
    have hsub : (Finset.univ.filter fun c : V → Fin b ↦ (W.image c \ C.image c).card < 2 * k) ⊆
        Finset.univ.filter fun c : V → Fin b ↦ 6 * (k : ℝ) ≤ totalBad c := by
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_rel c (Finset.mem_filter.mp hc).2⟩
    have htot_pos : (0 : ℝ) < (Fintype.card (V → Fin b) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h6k_pos : (0 : ℝ) < 6 * (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      linarith
    have hmk := uniform_markov totalBad (fun c ↦ Finset.sum_nonneg fun i _ ↦ by
      simp only [badInd]; split_ifs <;> norm_num) h6k_pos
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      htot_pos.le).trans (hmk.trans ?_)
    rw [← div_div]
    exact (div_le_div_of_nonneg_right hE_bad h6k_pos.le).trans_eq (div_div _ _ _)
  rw [uniformOfFintype_prob_eq]
  have hunion : (Finset.univ.filter fun c : V → Fin b ↦ ¬HeavyGoodColoring M c u W k) ⊆
      (Finset.univ.filter fun c : V → Fin b ↦ ∃ w ∈ C.erase u, c w = c u) ∪
        (Finset.univ.filter fun c : V → Fin b ↦ (W.image c \ C.image c).card < 2 * k) := by
    intro c hc
    have hnot : ¬HeavyGoodColoring M c u W k := (Finset.mem_filter.mp hc).2
    by_cases h1 : ∀ w ∈ M.verts, w ≠ u → c w ≠ c u
    · have h2 : (W.image c \ C.image c).card < 2 * k := by
        refine Nat.lt_of_not_ge fun hge ↦ hnot ⟨h1, ?_⟩
        rw [← Set.ncard_coe_finset] at hge
        convert hge using 2
        ext j
        simp [C]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · push Not at h1
      obtain ⟨w, hwM, hwu, hcw⟩ := h1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, w, Finset.mem_erase.mpr ⟨hwu, Set.mem_toFinset.mpr hwM⟩, hcw⟩)
  have htot_pos : (0 : ℝ) < (Fintype.card (V → Fin b) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_u : ((Finset.univ.filter fun c : V → Fin b ↦ ¬HeavyGoodColoring M c u W k).card : ℝ) ≤
      ((Finset.univ.filter fun c : V → Fin b ↦ ∃ w ∈ C.erase u, c w = c u).card : ℝ) +
      ((Finset.univ.filter fun c : V → Fin b ↦ (W.image c \ C.image c).card < 2 * k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  have hstep :
      ((Finset.univ.filter fun c : V → Fin b ↦ ¬HeavyGoodColoring M c u W k).card : ℝ) /
        (Fintype.card (V → Fin b) : ℝ) ≤
        2 * (k : ℝ) / (b : ℝ) + (8 * (k : ℝ)) * (10 * (k : ℝ)) / ((b : ℝ) * (6 * (k : ℝ))) := by
    calc
      ((Finset.univ.filter fun c : V → Fin b ↦ ¬HeavyGoodColoring M c u W k).card : ℝ) /
          (Fintype.card (V → Fin b) : ℝ)
          ≤ (((Finset.univ.filter fun c : V → Fin b ↦ ∃ w ∈ C.erase u, c w = c u).card : ℝ) +
              ((Finset.univ.filter fun c : V → Fin b ↦
                (W.image c \ C.image c).card < 2 * k).card : ℝ)) /
              (Fintype.card (V → Fin b) : ℝ) :=
            div_le_div_of_nonneg_right hcard_u htot_pos.le
      _ = ((Finset.univ.filter fun c : V → Fin b ↦ ∃ w ∈ C.erase u, c w = c u).card : ℝ) /
            (Fintype.card (V → Fin b) : ℝ) +
          ((Finset.univ.filter fun c : V → Fin b ↦
              (W.image c \ C.image c).card < 2 * k).card : ℝ) /
            (Fintype.card (V → Fin b) : ℝ) := add_div _ _ _
      _ ≤ 2 * (k : ℝ) / (b : ℝ) +
          (8 * (k : ℝ)) * (10 * (k : ℝ)) / ((b : ℝ) * (6 * (k : ℝ))) := add_le_add hprob_E1 hprob_E2
  refine hstep.trans ?_
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsimp : 2 * (k : ℝ) / ((b : ℕ) : ℝ) +
      (8 * (k : ℝ)) * (10 * (k : ℝ)) / (((b : ℕ) : ℝ) * (6 * (k : ℝ))) = 23 / 150 := by
    simp only [b, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [hsimp]
  norm_num

/-- Product-event failure bound: if a single-trial bad event `B ⊆ Ω` has probability `≤ q`,
then failing in all `r` independent uniform trials has probability `≤ q ^ r`. -/
private lemma uniform_iid_all_bad_prob_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (B : Ω → Prop) {r : ℕ} {q : ℝ}
    (hq : ((uniformOfFintype Ω).toOuterMeasure {ω | B ω}).toReal ≤ q) :
    ((uniformOfFintype (Fin r → Ω)).toOuterMeasure {cs | ∀ t : Fin r, B (cs t)}).toReal ≤
      q ^ r := by
  classical
  rw [uniformOfFintype_prob_eq] at hq ⊢
  let S := Finset.univ.filter B
  have hfilt : (Finset.univ.filter fun cs : Fin r → Ω ↦ ∀ t : Fin r, B (cs t)).card =
      S.card ^ r := by
    let e : {cs : Fin r → Ω // ∀ t, B (cs t)} ≃ (Fin r → S) :=
      { toFun := fun ⟨cs, hcs⟩ t ↦ ⟨cs t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs t⟩⟩
        invFun := fun f ↦ ⟨fun t ↦ (f t).1, fun t ↦ (Finset.mem_filter.mp (f t).2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  rw [hfilt, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) hq r

omit [DecidableEq V] in
/-- Shared heavy-vertex setup: any vertex of degree `≥ 10 * k` in a graph with matching size `≤ k`
has an `8 * k`-element subset of neighbors outside `V(M)`. -/
private lemma heavy_neighbor_subset_exists (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) {k : ℕ} (hm : M.edgeSet.ncard ≤ k)
    {u : V} (hdeg : 10 * k ≤ G.degree u) :
    ∃ W : Finset V, W.card = 8 * k ∧ (∀ w ∈ W, G.Adj u w) ∧ (∀ w ∈ W, w ∉ M.verts) := by
  classical
  let S := G.neighborFinset u \ M.verts.toFinset
  have hC_card : M.verts.toFinset.card ≤ 2 * k := by
    have h1 := isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM
    have h2 : M.verts.toFinset.card = M.verts.ncard := by
      rw [← Set.ncard_coe_finset M.verts.toFinset, Set.coe_toFinset]
    omega
  have hS_card : 8 * k ≤ S.card := by
    have h1 : (G.neighborFinset u).card ≤ S.card + M.verts.toFinset.card := by
      rw [Finset.card_sdiff_add_card]
      exact Finset.card_le_card Finset.subset_union_left
    rw [G.card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hS_card
  exact ⟨W, hWcard, fun w hw ↦ (mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp (hWsub hw)).1,
    fun w hw hm' ↦ (Finset.mem_sdiff.mp (hWsub hw)).2 (Set.mem_toFinset.mpr hm')⟩

omit [DecidableEq V] in
/-- Shared light-edge endpoint extractor. -/
private lemma light_edge_endpoints (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} {T : ℕ} {e : Sym2 V} (heM : e ∈ M.edgeSet)
    (hdeg : ∀ u ∈ e, G.degree u < T) :
    ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ G.degree u < T ∧ G.degree v < T := by
  induction e using Sym2.ind with
  | _ u v =>
    exact ⟨u, v, rfl, M.adj_sub heM, hdeg u (Sym2.mem_mk_left u v), hdeg v (Sym2.mem_mk_right u v)⟩

omit [DecidableEq V] in
/-- Shared cardinality bound `|M_light| + |H| ≤ 2 * |M|`. -/
private lemma card_light_add_heavy_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) (T : ℕ) :
    ({e ∈ M.edgeSet | ∀ u ∈ e, G.degree u < T}).ncard +
      ({u ∈ M.verts | T ≤ G.degree u}).ncard ≤ 2 * M.edgeSet.ncard := by
  classical
  let M_light := M.edgeSet.toFinset.filter fun e ↦ ∀ u ∈ e, G.degree u < T
  let H := M.verts.toFinset.filter fun u ↦ T ≤ G.degree u
  have hL_eq : ({e ∈ M.edgeSet | ∀ u ∈ e, G.degree u < T}).ncard = M_light.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [M_light]
  have hH_eq : ({u ∈ M.verts | T ≤ G.degree u}).ncard = H.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [H]
  rw [hL_eq, hH_eq]
  let L_verts : Finset V := M.verts.toFinset.filter fun u ↦ G.degree u < T
  have hdisj_LH : Disjoint L_verts H := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hsub_V : L_verts ∪ H ⊆ M.verts.toFinset :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2L : 2 * M_light.card ≤ L_verts.card := by
    let subL := matchingOfEdgeFinset G M_light fun e he ↦
      M.edgeSet_subset (Set.mem_toFinset.mp (Finset.mem_filter.mp he).1)
    have hsubL_match : subL.IsMatching := isMatching_matchingOfEdgeFinset G M_light _ (by
      intro e₁ he₁ e₂ he₂ v hv₁ hv₂
      have hm1 : e₁ ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp he₁).1
      have hm2 : e₂ ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp he₂).1
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have hab : M.Adj a b := hm1
          have hcd : M.Adj c d := hm2
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
          · rw [(hM (M.edge_vert hab)).unique hab hcd]
          · rw [(hM (M.edge_vert hab)).unique hab hcd.symm, Sym2.eq_swap]
          · rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd, Sym2.eq_swap]
          · rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd.symm])
    have hverts_eq := isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hsubL_match
    rw [edgeSet_matchingOfEdgeFinset, Set.ncard_coe_finset] at hverts_eq
    rw [← hverts_eq, ← Set.ncard_coe_finset L_verts]
    refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
    obtain ⟨e, heL, hve⟩ := (mem_verts_matchingOfEdgeFinset_iff _ _ _ v).mp hv
    have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp heL).1
    have hvM : v ∈ M.verts := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact M.edge_vert heM
        · exact M.edge_vert heM.symm
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Set.mem_toFinset.mpr hvM, (Finset.mem_filter.mp heL).2 v hve⟩)
  have hcard_u := Finset.card_le_card hsub_V
  rw [Finset.card_union_of_disjoint hdisj_LH] at hcard_u
  have hV_card : M.verts.toFinset.card = 2 * M.edgeSet.ncard := by
    rw [← isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM,
      ← Set.ncard_coe_finset, Set.coe_toFinset]
  change M_light.card + H.card ≤ 2 * M.edgeSet.ncard
  omega

/-- Core coloring-level bound: across `r` independent uniform colorings
`cs : Fin r → V → Fin (100 * k)`, the probability that any light edge or heavy vertex fails in all
`r` trials is at most `2 * k * (1 / 4) ^ r`, and whenever all succeed, every valid selector
produces a matching of size `matchingSize G`. -/
theorem sampleWithSelector_exact_prob_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {k r : ℕ} (hk : 1 ≤ k) (hm : matchingSize G ≤ k)
    (sel : ∀ (cs : Fin r → (V → Fin (100 * k))) (t : Fin r) (K : Finset (Fin (100 * k))),
      (colorClassEdges G (cs t) K).Nonempty → Sym2 V)
    (hsel : ∀ cs t K h, sel cs t K h ∈ colorClassEdges G (cs t) K) :
    let _ : NeZero (100 * k) := ⟨by omega⟩
    ((uniformOfFintype (Fin r → (V → Fin (100 * k)))).toOuterMeasure
      {cs | matchingSize (SimpleGraph.fromEdgeSet
        (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) < matchingSize G}).toReal ≤
      2 * (k : ℝ) * (1 / 4 : ℝ) ^ r := by
  classical
  intro _
  let b := 100 * k
  obtain ⟨M, hM, hmax⟩ := exists_max_matching G
  let M_edges := M.edgeSet.toFinset
  let M_light := M_edges.filter fun e ↦ ∀ u ∈ e, G.degree u < 10 * k
  let H := M.verts.toFinset.filter fun u ↦ 10 * k ≤ G.degree u
  have hW_exists : ∀ u ∈ H, ∃ W : Finset V,
      W.card = 8 * k ∧ (∀ w ∈ W, G.Adj u w) ∧ (∀ w ∈ W, w ∉ M.verts) := fun u hu ↦
    heavy_neighbor_subset_exists G hM (hmax.le.trans hm) (Finset.mem_filter.mp hu).2
  have hlight_end : ∀ e ∈ M_light, ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧
      G.degree u < 10 * k ∧ G.degree v < 10 * k := fun e he ↦
    light_edge_endpoints G (Set.mem_toFinset.mp (Finset.mem_filter.mp he).1)
      (Finset.mem_filter.mp he).2
  let badLight (e : M_light) (cs : Fin r → (V → Fin b)) : Prop :=
    let u := Classical.choose (hlight_end e.1 e.2)
    let v := Classical.choose (Classical.choose_spec (hlight_end e.1 e.2))
    ∀ t : Fin r, ¬LightGoodColoring G M (cs t) u v
  let badHeavy (u : H) (cs : Fin r → (V → Fin b)) : Prop :=
    let W := Classical.choose (hW_exists u.1 u.2)
    ∀ t : Fin r, ¬HeavyGoodColoring M (cs t) u.1 W k
  have hgood_implies : ∀ cs : Fin r → (V → Fin b),
      (¬∃ e : M_light, badLight e cs) → (¬∃ u : H, badHeavy u cs) →
      matchingSize G ≤ matchingSize (SimpleGraph.fromEdgeSet
        (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) := by
    intro cs hnoL hnoH
    have hE_S := sampleWithSelector_subset G cs (sel cs) (hsel cs)
    have hbd := exists_matching_of_light_and_heavy G hM hmax (10 * k)
      (sampleWithSelector G cs (sel cs)) hE_S
    dsimp only at hbd
    have hncL : ({e ∈ M.edgeSet |
        (∀ u ∈ e, G.degree u < 10 * k) ∧ e ∉ sampleWithSelector G cs (sel cs)}).ncard =
        (M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [M_light, M_edges, and_assoc]
    have hncH : ({u ∈ M.verts | 10 * k ≤ G.degree u ∧
        ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
          2 * matchingSize G}).ncard =
        (H.filter fun u ↦ ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
          2 * matchingSize G).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [H, and_assoc]
    rw [hncL, hncH] at hbd
    have hzeroL : (M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hnot
      apply hnot
      have hnotb : ¬badLight ⟨e, he⟩ cs := fun hb ↦ hnoL ⟨⟨e, he⟩, hb⟩
      simp only [badLight, not_forall, not_not] at hnotb
      obtain ⟨t, ht⟩ := hnotb
      have hspec := Classical.choose_spec (Classical.choose_spec (hlight_end e he))
      rw [hspec.1]
      exact (mem_sampleWithSelector_iff G cs (sel cs) _).mpr ⟨t,
        mem_sampleOne_of_lightGood G hM hmax (cs t) (sel cs t) (hsel cs t) hspec.2.1 ht⟩
    have hzeroH : (H.filter fun u ↦
        ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
          2 * matchingSize G).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hlt
      have hnotb : ¬badHeavy ⟨u, hu⟩ cs := fun hb ↦ hnoH ⟨⟨u, hu⟩, hb⟩
      simp only [badHeavy, not_forall, not_not] at hnotb
      obtain ⟨t, ht⟩ := hnotb
      have hWspec := Classical.choose_spec (hW_exists u hu)
      have huM : u ∈ M.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp hu).1
      have hdeg_t := deg_sampleOne_of_heavyGood G hM hmax (cs t) (sel cs t) (hsel cs t)
        huM hWspec.2.1 ht
      have hsub_t : ((sampleOneWithSelector G (cs t) (sel cs t)).filter fun e ↦ u ∈ e) ⊆
          (sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e :=
        Finset.filter_subset_filter _
          (sampleOneWithSelector_subset_sampleWithSelector G cs (sel cs) t)
      have hge := hdeg_t.trans (Finset.card_le_card hsub_t)
      omega
    rw [hzeroL, hzeroH, Nat.sub_zero, Nat.sub_zero] at hbd
    exact hbd
  rw [uniformOfFintype_prob_eq]
  have hsub : (Finset.univ.filter fun cs : Fin r → (V → Fin b) ↦
        matchingSize (SimpleGraph.fromEdgeSet
          (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) < matchingSize G) ⊆
      (Finset.univ.biUnion fun e : M_light ↦ Finset.univ.filter (badLight e)) ∪
        (Finset.univ.biUnion fun u : H ↦ Finset.univ.filter (badHeavy u)) := by
    intro cs hcs
    have hlt := (Finset.mem_filter.mp hcs).2
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hnoL : ¬∃ e : M_light, badLight e cs := by
      rintro ⟨e, he⟩
      exact hnot.1 (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
    have hnoH : ¬∃ u : H, badHeavy u cs := by
      rintro ⟨u, hu⟩
      exact hnot.2 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩)
    exact (not_lt_of_ge (hgood_implies cs hnoL hnoH)) hlt
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin r → (V → Fin b)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_le :
      ((Finset.univ.filter fun cs : Fin r → (V → Fin b) ↦
          matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) < matchingSize G).card : ℝ) ≤
      (∑ e : M_light, ((Finset.univ.filter (badLight e)).card : ℝ)) +
        ∑ u : H, ((Finset.univ.filter (badHeavy u)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have hlight_each : ∀ e : M_light,
      ((Finset.univ.filter (badLight e)).card : ℝ) /
        (Fintype.card (Fin r → (V → Fin b)) : ℝ) ≤ (1 / 4 : ℝ) ^ r := by
    intro e
    rw [← uniformOfFintype_prob_eq]
    have hspec := Classical.choose_spec (Classical.choose_spec (hlight_end e.1 e.2))
    exact uniform_iid_all_bad_prob_le _ (lightGood_fail_prob_le G hM hk (hmax.le.trans hm)
      hspec.2.1.ne hspec.2.2.1 hspec.2.2.2)
  have hheavy_each : ∀ u : H,
      ((Finset.univ.filter (badHeavy u)).card : ℝ) /
        (Fintype.card (Fin r → (V → Fin b)) : ℝ) ≤ (1 / 4 : ℝ) ^ r := by
    intro u
    rw [← uniformOfFintype_prob_eq]
    have hWspec := Classical.choose_spec (hW_exists u.1 u.2)
    exact uniform_iid_all_bad_prob_le _ (heavyGood_fail_prob_le hM hk (hmax.le.trans hm)
      hWspec.1 hWspec.2.2)
  have hcount_le : M_light.card + H.card ≤ 2 * k := by
    have h1 := card_light_add_heavy_le G hM (10 * k)
    have hL_eq : ({e ∈ M.edgeSet | ∀ u ∈ e, G.degree u < 10 * k}).ncard = M_light.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [M_light, M_edges]
    have hH_eq : ({u ∈ M.verts | 10 * k ≤ G.degree u}).ncard = H.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [H]
    omega
  calc
    ((Finset.univ.filter fun cs : Fin r → (V → Fin b) ↦
          matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) < matchingSize G).card : ℝ) /
        (Fintype.card (Fin r → (V → Fin b)) : ℝ)
        ≤ ((∑ e : M_light, ((Finset.univ.filter (badLight e)).card : ℝ)) +
            ∑ u : H, ((Finset.univ.filter (badHeavy u)).card : ℝ)) /
          (Fintype.card (Fin r → (V → Fin b)) : ℝ) :=
            div_le_div_of_nonneg_right hcard_le htot_pos.le
    _ = (∑ e : M_light, ((Finset.univ.filter (badLight e)).card : ℝ) /
          (Fintype.card (Fin r → (V → Fin b)) : ℝ)) +
        ∑ u : H, ((Finset.univ.filter (badHeavy u)).card : ℝ) /
          (Fintype.card (Fin r → (V → Fin b)) : ℝ) := by
          rw [add_div, Finset.sum_div, Finset.sum_div]
    _ ≤ (∑ _ : M_light, (1 / 4 : ℝ) ^ r) + ∑ _ : H, (1 / 4 : ℝ) ^ r :=
          add_le_add (Finset.sum_le_sum fun e _ ↦ hlight_each e)
            (Finset.sum_le_sum fun u _ ↦ hheavy_each u)
    _ = ((M_light.card + H.card : ℕ) : ℝ) * (1 / 4 : ℝ) ^ r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            Nat.cast_add]
          ring
    _ ≤ 2 * (k : ℝ) * (1 / 4 : ℝ) ^ r := by
          have h1 : ((M_light.card + H.card : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hcount_le
          exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Lemma `lem:Sample`** (`main.tex:1026-1033`, citing Chitnis et al. SODA 2016, Theorem 4):
when `m(G) ≤ k` (`k ≥ 1`), for any polynomial exponent `c ≥ 1`, choosing
`r = c * Nat.clog 2 (2 * k) + 1` (which is `O(log k)`), the random edge set
`Sample_{100k, 2, r}` contains a matching of size `m(G)` with probability at least
`1 - 1 / k ^ c`. -/
theorem samplePMF_contains_max_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hm : matchingSize G ≤ k) :
    let _ : NeZero (100 * k) := ⟨by omega⟩
    let r := c * Nat.clog 2 (2 * k) + 1
    1 - 1 / (k : ℝ) ^ c ≤
      ((samplePMF G (100 * k) r).toOuterMeasure
        {E_S | matchingSize G ≤
          matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V)))}).toReal := by
  classical
  intro _ r
  let b := 100 * k
  let Kset := (Finset.univ : Finset (Fin b)).powersetCard 2
  let edgeKernel (c_col : V → Fin b) : PMF (Finset (Sym2 V)) :=
    (pi fun K : Kset ↦
      if h : (colorClassEdges G c_col K.1).Nonempty then
        (uniformOfFinset (colorClassEdges G c_col K.1) h).map some
      else PMF.pure none).map fun pick ↦
      Finset.univ.biUnion fun K : Kset ↦
        match pick K with
        | some e => {e}
        | none => ∅
  have hsample_eq : samplePMF G b r =
      (uniformOfFintype (Fin r → (V → Fin b))).bind fun cs ↦
        (piFin fun t : Fin r ↦ edgeKernel (cs t)).map fun S ↦ Finset.univ.biUnion S :=
    samplePMF_eq_bind_piFin G b r
  have hbad_le :
      ((samplePMF G b r).toOuterMeasure
        {E_S | matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V))) <
          matchingSize G}).toReal ≤ 2 * (k : ℝ) * (1 / 4 : ℝ) ^ r := by
    let selWorst : ∀ (cs : Fin r → (V → Fin b)) (t : Fin r) (K : Finset (Fin b)),
        (colorClassEdges G (cs t) K).Nonempty → Sym2 V := fun cs ↦
      if h : ∃ sel : ∀ (t : Fin r) (K : Finset (Fin b)),
          (colorClassEdges G (cs t) K).Nonempty → Sym2 V,
          (∀ t K hK, sel t K hK ∈ colorClassEdges G (cs t) K) ∧
          matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G cs sel : Set (Sym2 V))) < matchingSize G then
        Classical.choose h
      else fun _ _ hK ↦ Classical.choose hK
    have hselWorst_valid : ∀ cs t K hK, selWorst cs t K hK ∈ colorClassEdges G (cs t) K := by
      intro cs t K hK
      dsimp only [selWorst]
      split_ifs with h
      · exact (Classical.choose_spec h).1 t K hK
      · exact Classical.choose_spec hK
    have hsupport_sub : ∀ cs : Fin r → (V → Fin b), ∀ E_S,
        E_S ∈ ((piFin fun t : Fin r ↦ edgeKernel (cs t)).map
            fun S ↦ Finset.univ.biUnion S).support →
        matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V))) < matchingSize G →
        matchingSize (SimpleGraph.fromEdgeSet
          (sampleWithSelector G cs (selWorst cs) : Set (Sym2 V))) < matchingSize G := by
      intro cs E_S hsupp hlt
      obtain ⟨S, hSsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hsupp
      rw [mem_support_piFin_iff] at hSsupp
      have hpick_ex : ∀ t : Fin r, ∃ pick : Kset → Option (Sym2 V),
          (∀ K : Kset, ∀ h : (colorClassEdges G (cs t) K.1).Nonempty,
            ∃ e ∈ colorClassEdges G (cs t) K.1, pick K = some e) ∧
          (∀ K : Kset, ¬(colorClassEdges G (cs t) K.1).Nonempty → pick K = none) ∧
          S t = Finset.univ.biUnion fun K : Kset ↦
            match pick K with | some e => {e} | none => ∅ := by
        intro t
        obtain ⟨pick, hpsupp, hSeq⟩ := (PMF.mem_support_map_iff _ _ _).mp (hSsupp t)
        rw [mem_support_pi_iff] at hpsupp
        refine ⟨pick, fun K hK ↦ ?_, fun K hK ↦ ?_, hSeq.symm⟩
        · have hk' := hpsupp K
          rw [dite_eq_left hK, PMF.mem_support_map_iff] at hk'
          obtain ⟨e, he, hpe⟩ := hk'
          rw [mem_support_uniformOfFinset_iff] at he
          exact ⟨e, he, hpe.symm⟩
        · have hk' := hpsupp K
          rw [dite_eq_right hK, PMF.mem_support_pure_iff] at hk'
          exact hk'
      let sel_S : ∀ (t : Fin r) (K : Finset (Fin b)),
          (colorClassEdges G (cs t) K).Nonempty → Sym2 V := fun t K hK ↦
        if hK2 : K ∈ Kset then
          Classical.choose ((Classical.choose_spec (hpick_ex t)).1 ⟨K, hK2⟩ hK)
        else Classical.choose hK
      have hsel_S_valid : ∀ t K hK, sel_S t K hK ∈ colorClassEdges G (cs t) K := by
        intro t K hK
        dsimp only [sel_S]
        split_ifs with hK2
        · exact (Classical.choose_spec ((Classical.choose_spec (hpick_ex t)).1 ⟨K, hK2⟩ hK)).1
        · exact Classical.choose_spec hK
      have hEq_ES : sampleWithSelector G cs sel_S = Finset.univ.biUnion S := by
        ext e
        rw [mem_sampleWithSelector_iff, Finset.mem_biUnion]
        constructor
        · rintro ⟨t, ht⟩
          obtain ⟨K, hK2, hne, rfl⟩ := (mem_sampleOneWithSelector_iff G (cs t) (sel_S t) e).mp ht
          refine ⟨t, Finset.mem_univ t, ?_⟩
          rw [(Classical.choose_spec (hpick_ex t)).2.2]
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨⟨K, hK2⟩, ?_⟩
          have hspec :=
            Classical.choose_spec ((Classical.choose_spec (hpick_ex t)).1 ⟨K, hK2⟩ hne)
          rw [hspec.2, Finset.mem_singleton]
          dsimp only [sel_S]
          exact dite_eq_left (show K ∈ Kset from hK2)
        · rintro ⟨t, _, het⟩
          rw [(Classical.choose_spec (hpick_ex t)).2.2] at het
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at het
          obtain ⟨⟨K, hK2⟩, heK⟩ := het
          refine ⟨t, (mem_sampleOneWithSelector_iff G (cs t) (sel_S t) e).mpr ?_⟩
          by_cases hne : (colorClassEdges G (cs t) K).Nonempty
          · have hspec :=
              Classical.choose_spec ((Classical.choose_spec (hpick_ex t)).1 ⟨K, hK2⟩ hne)
            rw [hspec.2, Finset.mem_singleton] at heK
            refine ⟨K, hK2, hne, ?_⟩
            dsimp only [sel_S]
            rw [dite_eq_left (show K ∈ Kset from hK2)]
            exact heK
          · rw [(Classical.choose_spec (hpick_ex t)).2.1 ⟨K, hK2⟩ hne] at heK
            exact False.elim (Finset.notMem_empty _ heK)
      have hex_bad : ∃ sel : ∀ (t : Fin r) (K : Finset (Fin b)),
          (colorClassEdges G (cs t) K).Nonempty → Sym2 V,
          (∀ t K hK, sel t K hK ∈ colorClassEdges G (cs t) K) ∧
          matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G cs sel : Set (Sym2 V))) < matchingSize G :=
        ⟨sel_S, hsel_S_valid, hEq_ES.symm ▸ hlt⟩
      simpa only [selWorst, dite_eq_left hex_bad] using (Classical.choose_spec hex_bad).2
    let badSet : Set (Finset (Sym2 V)) :=
      {E_S | matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V))) < matchingSize G}
    let badCs : Set (Fin r → (V → Fin b)) :=
      {cs | matchingSize (SimpleGraph.fromEdgeSet
        (sampleWithSelector G cs (selWorst cs) : Set (Sym2 V))) < matchingSize G}
    have hbound_enn : (samplePMF G b r).toOuterMeasure badSet ≤
        (uniformOfFintype (Fin r → (V → Fin b))).toOuterMeasure badCs := by
      rw [hsample_eq, toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
      simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_le_tsum fun cs ↦ ?_
      by_cases hcs : cs ∈ badCs
      · rw [Set.indicator_of_mem hcs, Pi.one_apply, mul_one]
        calc
          ∑' E_S, uniformOfFintype (Fin r → (V → Fin b)) cs *
              ((piFin fun t ↦ edgeKernel (cs t)).map (fun S ↦ Finset.univ.biUnion S)) E_S *
              badSet.indicator 1 E_S
              = uniformOfFintype (Fin r → (V → Fin b)) cs *
                  ∑' E_S, ((piFin fun t ↦ edgeKernel (cs t)).map
                    (fun S ↦ Finset.univ.biUnion S)) E_S * badSet.indicator 1 E_S := by
                  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
          _ ≤ uniformOfFintype (Fin r → (V → Fin b)) cs * 1 := by
                refine mul_le_mul' le_rfl ?_
                rw [← toOuterMeasure_eq_tsum_mul_indicator]
                exact toOuterMeasure_le_one _ _
          _ = uniformOfFintype (Fin r → (V → Fin b)) cs := mul_one _
      · rw [Set.indicator_of_notMem hcs, mul_zero]
        refine le_of_eq (tsum_eq_zero_iff.mpr fun E_S ↦ ?_)
        by_cases hE : E_S ∈ badSet
        · by_cases hsupp : E_S ∈ ((piFin fun t ↦ edgeKernel (cs t)).map
              fun S ↦ Finset.univ.biUnion S).support
          · exact False.elim (hcs (hsupport_sub cs E_S hsupp hE))
          · rw [PMF.mem_support_iff, not_not] at hsupp
            simp [hsupp]
        · rw [Set.indicator_of_notMem hE, mul_zero]
    have htoReal := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hbound_enn
    exact htoReal.trans (sampleWithSelector_exact_prob_bound G hk hm selWorst hselWorst_valid)
  have harith : 2 * (k : ℝ) * (1 / 4 : ℝ) ^ r ≤ 1 / (k : ℝ) ^ c := by
    have hpow2 : (2 * k : ℕ) ≤ 2 ^ Nat.clog 2 (2 * k) := Nat.le_pow_clog (by omega) (2 * k)
    have hpow2_r : (2 * (k : ℝ)) ≤ (2 : ℝ) ^ Nat.clog 2 (2 * k) := by exact_mod_cast hpow2
    have h4 : (4 : ℝ) ^ r = ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ (2 * c) * 4 := by
      simp only [r]
      rw [pow_add, pow_one, pow_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        ← pow_mul]
      congr 1; ring
    have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (2 * k) := by
      have : (k : ℝ) ≤ 2 * (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      exact this.trans hpow2_r
    have hpow_ge : (2 * (k : ℝ)) * (k : ℝ) ^ c ≤ (4 : ℝ) ^ r := by
      rw [h4]
      have hkc : (k : ℝ) ^ c ≤ ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ c :=
        pow_le_pow_left₀ (by positivity) hk_le_2k c
      have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ (c - 1) :=
        one_le_pow₀ (one_le_pow₀ (by norm_num))
      have hsplit : ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ (2 * c) =
          ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ c * ((2 : ℝ) ^ Nat.clog 2 (2 * k)) *
            ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ (c - 1) := by
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      rw [hsplit]
      have h1 : (2 * (k : ℝ)) * (k : ℝ) ^ c ≤
          ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ c * ((2 : ℝ) ^ Nat.clog 2 (2 * k)) := by
        have hkc' := mul_le_mul hpow2_r hkc (by positivity) (by positivity)
        linarith
      have hge4 : (1 : ℝ) ≤ ((2 : ℝ) ^ Nat.clog 2 (2 * k)) ^ (c - 1) * 4 := by linarith
      have hres := h1.trans (le_mul_of_one_le_right (by positivity) hge4)
      linarith
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hcompl := toOuterMeasure_toReal_add_compl (samplePMF G (100 * k) r)
    {E_S | matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V))) < matchingSize G}
  have hset : {E_S : Finset (Sym2 V) |
      matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V))) < matchingSize G}ᶜ =
      {E_S : Finset (Sym2 V) |
        matchingSize G ≤ matchingSize (SimpleGraph.fromEdgeSet (E_S : Set (Sym2 V)))} := by
    ext E_S; simp [not_lt]
  rw [hset] at hcompl
  dsimp only [b] at hbad_le
  linarith

/-- Constant-trial (`r = 3`) approximate small-matching bound: when `m(G) ≤ k` (`k ≥ 1`),
`3` independent trials of `Sample_{100k, 2, 1}` with any valid selector contain a matching of
size at least `(3 / 4) * m(G)` with probability at least `7 / 8`. -/
theorem sampleWithSelector_three_trials_approx (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hm : matchingSize G ≤ k)
    (sel : ∀ (cs : Fin 3 → (V → Fin (100 * k))) (t : Fin 3) (K : Finset (Fin (100 * k))),
      (colorClassEdges G (cs t) K).Nonempty → Sym2 V)
    (hsel : ∀ cs t K h, sel cs t K h ∈ colorClassEdges G (cs t) K) :
    let _ : NeZero (100 * k) := ⟨by omega⟩
    ((uniformOfFintype (Fin 3 → (V → Fin (100 * k)))).toOuterMeasure
      {cs | (matchingSize (SimpleGraph.fromEdgeSet
        (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) : ℝ) <
        (3 / 4 : ℝ) * (matchingSize G : ℝ)}).toReal ≤ 1 / 8 := by
  classical
  intro _
  rcases Nat.eq_zero_or_pos (matchingSize G) with hm0 | hm_pos
  · rw [uniformOfFintype_prob_eq]
    have hempty : (Finset.univ.filter fun cs : Fin 3 → (V → Fin (100 * k)) ↦
        (matchingSize (SimpleGraph.fromEdgeSet
          (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) : ℝ) <
        (3 / 4 : ℝ) * (matchingSize G : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro cs _
      rw [hm0, Nat.cast_zero, mul_zero, not_lt]
      exact Nat.cast_nonneg _
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    norm_num
  · let b := 100 * k
    obtain ⟨M, hM, hmax⟩ := exists_max_matching G
    let M_edges := M.edgeSet.toFinset
    let M_light := M_edges.filter fun e ↦ ∀ u ∈ e, G.degree u < 10 * k
    let H := M.verts.toFinset.filter fun u ↦ 10 * k ≤ G.degree u
    have hW_exists : ∀ u ∈ H, ∃ W : Finset V,
        W.card = 8 * k ∧ (∀ w ∈ W, G.Adj u w) ∧ (∀ w ∈ W, w ∉ M.verts) := fun u hu ↦
      heavy_neighbor_subset_exists G hM (hmax.le.trans hm) (Finset.mem_filter.mp hu).2
    have hlight_end : ∀ e ∈ M_light, ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧
        G.degree u < 10 * k ∧ G.degree v < 10 * k := fun e he ↦
      light_edge_endpoints G (Set.mem_toFinset.mp (Finset.mem_filter.mp he).1)
        (Finset.mem_filter.mp he).2
    let badLight (e : M_light) (cs : Fin 3 → (V → Fin b)) : Prop :=
      let u := Classical.choose (hlight_end e.1 e.2)
      let v := Classical.choose (Classical.choose_spec (hlight_end e.1 e.2))
      ∀ t : Fin 3, ¬LightGoodColoring G M (cs t) u v
    let badHeavy (u : H) (cs : Fin 3 → (V → Fin b)) : Prop :=
      let W := Classical.choose (hW_exists u.1 u.2)
      ∀ t : Fin 3, ¬HeavyGoodColoring M (cs t) u.1 W k
    let failCount (cs : Fin 3 → (V → Fin b)) : ℝ :=
      (∑ e : M_light, if badLight e cs then (1 : ℝ) else 0) +
        ∑ u : H, if badHeavy u cs then (1 : ℝ) else 0
    have hsub : (Finset.univ.filter fun cs : Fin 3 → (V → Fin b) ↦
          (matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) : ℝ) <
          (3 / 4 : ℝ) * (matchingSize G : ℝ)) ⊆
        Finset.univ.filter fun cs : Fin 3 → (V → Fin b) ↦
          (matchingSize G : ℝ) / 4 ≤ failCount cs := by
      intro cs hcs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt := (Finset.mem_filter.mp hcs).2
      have hbd := exists_matching_of_light_and_heavy G hM hmax (10 * k)
        (sampleWithSelector G cs (sel cs)) (sampleWithSelector_subset G cs (sel cs) (hsel cs))
      dsimp only at hbd
      have hncL : ({e ∈ M.edgeSet |
          (∀ u ∈ e, G.degree u < 10 * k) ∧ e ∉ sampleWithSelector G cs (sel cs)}).ncard =
          (M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [M_light, M_edges, and_assoc]
      have hncH : ({u ∈ M.verts | 10 * k ≤ G.degree u ∧
          ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
            2 * matchingSize G}).ncard =
          (H.filter fun u ↦ ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
            2 * matchingSize G).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [H, and_assoc]
      rw [hncL, hncH] at hbd
      have hL_le : (M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card ≤
          (Finset.univ.filter fun e : M_light ↦ badLight e cs).card := by
        let f : ↥(M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)) →
            ↥(Finset.univ.filter fun e : M_light ↦ badLight e cs) := fun ⟨e, he⟩ ↦
          have heL : e ∈ M_light := (Finset.mem_filter.mp he).1
          have hnot : e ∉ sampleWithSelector G cs (sel cs) := (Finset.mem_filter.mp he).2
          ⟨⟨e, heL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ by
            apply hnot
            have hspec := Classical.choose_spec (Classical.choose_spec (hlight_end e heL))
            rw [hspec.1]
            exact (mem_sampleWithSelector_iff G cs (sel cs) _).mpr ⟨t,
              mem_sampleOne_of_lightGood G hM hmax (cs t) (sel cs t) (hsel cs t) hspec.2.1 ht⟩⟩⟩
        have hf : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Subtype.ext (congrArg (fun x ↦ x.1.1) h)
        have hle := Fintype.card_le_of_injective f hf
        rw [Fintype.card_coe, Fintype.card_coe] at hle
        exact hle
      have hH_le : (H.filter fun u ↦
            ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
              2 * matchingSize G).card ≤
          (Finset.univ.filter fun u : H ↦ badHeavy u cs).card := by
        let f : ↥(H.filter fun u ↦
              ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
                2 * matchingSize G) →
            ↥(Finset.univ.filter fun u : H ↦ badHeavy u cs) := fun ⟨u, hu⟩ ↦
          have huH : u ∈ H := (Finset.mem_filter.mp hu).1
          have hlt' := (Finset.mem_filter.mp hu).2
          ⟨⟨u, huH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ by
            have hWspec := Classical.choose_spec (hW_exists u huH)
            have huM : u ∈ M.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp huH).1
            have hdeg_t := deg_sampleOne_of_heavyGood G hM hmax (cs t) (sel cs t) (hsel cs t)
              huM hWspec.2.1 ht
            have hsub_t := Finset.filter_subset_filter (fun e ↦ u ∈ e)
              (sampleOneWithSelector_subset_sampleWithSelector G cs (sel cs) t)
            have hge := hdeg_t.trans (Finset.card_le_card hsub_t)
            omega⟩⟩
        have hf : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Subtype.ext (congrArg (fun x ↦ x.1.1) h)
        have hle := Fintype.card_le_of_injective f hf
        rw [Fintype.card_coe, Fintype.card_coe] at hle
        exact hle
      have hfail_eq : failCount cs =
          ((Finset.univ.filter fun e : M_light ↦ badLight e cs).card : ℝ) +
          ((Finset.univ.filter fun u : H ↦ badHeavy u cs).card : ℝ) := by
        simp only [failCount, Finset.sum_boole]
      have hbd_r : (matchingSize G : ℝ) -
          ((M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card : ℝ) -
          ((H.filter fun u ↦ ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
              2 * matchingSize G).card : ℝ) ≤
          (matchingSize (SimpleGraph.fromEdgeSet
            (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) : ℝ) := by
        have hbd' : matchingSize G -
            (M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card -
            (H.filter fun u ↦ ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
              2 * matchingSize G).card ≤
            matchingSize (SimpleGraph.fromEdgeSet
              (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) := hbd
        have h1 : matchingSize G ≤
            matchingSize (SimpleGraph.fromEdgeSet
              (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) +
            (M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card +
            (H.filter fun u ↦ ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
              2 * matchingSize G).card := by omega
        have h2 : (matchingSize G : ℝ) ≤
            (matchingSize (SimpleGraph.fromEdgeSet
              (sampleWithSelector G cs (sel cs) : Set (Sym2 V))) : ℝ) +
            ((M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card : ℝ) +
            ((H.filter fun u ↦ ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
              2 * matchingSize G).card : ℝ) := by exact_mod_cast h1
        linarith
      have hL_r : ((M_light.filter fun e ↦ e ∉ sampleWithSelector G cs (sel cs)).card : ℝ) ≤
          ((Finset.univ.filter fun e : M_light ↦ badLight e cs).card : ℝ) := by exact_mod_cast hL_le
      have hH_r : ((H.filter fun u ↦
            ((sampleWithSelector G cs (sel cs)).filter fun e ↦ u ∈ e).card <
              2 * matchingSize G).card : ℝ) ≤
          ((Finset.univ.filter fun u : H ↦ badHeavy u cs).card : ℝ) := by exact_mod_cast hH_le
      rw [hfail_eq]
      linarith
    have hcount_le : M_light.card + H.card ≤ 2 * matchingSize G := by
      have h1 := card_light_add_heavy_le G hM (10 * k)
      have hL_eq : ({e ∈ M.edgeSet | ∀ u ∈ e, G.degree u < 10 * k}).ncard = M_light.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [M_light, M_edges]
      have hH_eq : ({u ∈ M.verts | 10 * k ≤ G.degree u}).ncard = H.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [H]
      omega
    have hE_fail :
        (∑ cs : Fin 3 → (V → Fin b), failCount cs) / (Fintype.card (Fin 3 → (V → Fin b)) : ℝ) ≤
          (matchingSize G : ℝ) / 32 := by
      simp only [failCount, Finset.sum_add_distrib, add_div]
      rw [show (∑ cs : Fin 3 → (V → Fin b),
            ∑ e : M_light, if badLight e cs then (1 : ℝ) else 0) =
          ∑ e : M_light, ∑ cs : Fin 3 → (V → Fin b), if badLight e cs then (1 : ℝ) else 0 from
          Finset.sum_comm,
        show (∑ cs : Fin 3 → (V → Fin b),
            ∑ u : H, if badHeavy u cs then (1 : ℝ) else 0) =
          ∑ u : H, ∑ cs : Fin 3 → (V → Fin b), if badHeavy u cs then (1 : ℝ) else 0 from
          Finset.sum_comm,
        Finset.sum_div, Finset.sum_div]
      have hL_each : ∀ e : M_light,
          (∑ cs : Fin 3 → (V → Fin b), if badLight e cs then (1 : ℝ) else 0) /
            (Fintype.card (Fin 3 → (V → Fin b)) : ℝ) ≤ (1 / 4 : ℝ) ^ 3 := by
        intro e
        rw [Finset.sum_boole, ← uniformOfFintype_prob_eq]
        have hspec := Classical.choose_spec (Classical.choose_spec (hlight_end e.1 e.2))
        exact uniform_iid_all_bad_prob_le _ (lightGood_fail_prob_le G hM hk (hmax.le.trans hm)
          hspec.2.1.ne hspec.2.2.1 hspec.2.2.2)
      have hH_each : ∀ u : H,
          (∑ cs : Fin 3 → (V → Fin b), if badHeavy u cs then (1 : ℝ) else 0) /
            (Fintype.card (Fin 3 → (V → Fin b)) : ℝ) ≤ (1 / 4 : ℝ) ^ 3 := by
        intro u
        rw [Finset.sum_boole, ← uniformOfFintype_prob_eq]
        have hWspec := Classical.choose_spec (hW_exists u.1 u.2)
        exact uniform_iid_all_bad_prob_le _ (heavyGood_fail_prob_le hM hk (hmax.le.trans hm)
          hWspec.1 hWspec.2.2)
      calc
        (∑ e : M_light, (∑ cs : Fin 3 → (V → Fin b), if badLight e cs then (1 : ℝ) else 0) /
              (Fintype.card (Fin 3 → (V → Fin b)) : ℝ)) +
            ∑ u : H, (∑ cs : Fin 3 → (V → Fin b), if badHeavy u cs then (1 : ℝ) else 0) /
              (Fintype.card (Fin 3 → (V → Fin b)) : ℝ)
            ≤ (∑ _ : M_light, (1 / 4 : ℝ) ^ 3) + ∑ _ : H, (1 / 4 : ℝ) ^ 3 :=
              add_le_add (Finset.sum_le_sum fun e _ ↦ hL_each e)
                (Finset.sum_le_sum fun u _ ↦ hH_each u)
        _ = ((M_light.card + H.card : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 3 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
                Nat.cast_add]; ring
        _ ≤ (2 * (matchingSize G : ℝ)) * (1 / 4 : ℝ) ^ 3 := by
              have h1 : ((M_light.card + H.card : ℕ) : ℝ) ≤ 2 * (matchingSize G : ℝ) := by
                exact_mod_cast hcount_le
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (matchingSize G : ℝ) / 32 := by ring
    rw [uniformOfFintype_prob_eq]
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin 3 → (V → Fin b)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have ht_pos : (0 : ℝ) < (matchingSize G : ℝ) / 4 := by
      have : (0 : ℝ) < (matchingSize G : ℝ) := Nat.cast_pos.mpr hm_pos
      linarith
    have hmk := uniform_markov failCount (fun cs ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)) ht_pos
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      htot_pos.le).trans (hmk.trans ?_)
    rw [← div_div]
    refine (div_le_div_of_nonneg_right hE_fail ht_pos.le).trans_eq ?_
    have hm_ne : (matchingSize G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp
    ring

end EdgeSampling

end Papers.arxiv_2011_11706
