module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "On the Ramsey–Turán density of triangles", arXiv:2001.11474v2,
   https://arxiv.org/abs/2001.11474, DOI: https://doi.org/10.1007/s00493-021-4340-0. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RamseyTuran.Defs
public import PaperLib.Combinatorics.RamseyTuran.QuadraticBound
public import PaperLib.Combinatorics.RamseyTuran.Symmetrization
import PaperLib.Combinatorics.RamseyTuran.Extremal
import Mathlib.Tactic.FinCases

/-!
# Double Symmetrisation and the Strengthened Andrásfai Pentagon Inequality

Formalization of Lemma 2.9 (Eq. (2.1)) and Section 3.1 ("Andrásfai's result": Lemma 3.1, the
pentagon proof of Theorem 1.1 via Eq. (3.1), Proposition 3.2, Eq. (3.2), and Claim 3.3) of
Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *On the Ramsey–Turán density of triangles*
(`arXiv:2001.11474v2`, `main.tex`, lines 1157–1359).

Proposition 3.2 strengthens Andrásfai's 1962 pentagon upper bound `e(G) ≤ n^2 - 4ns + 5s^2` from
triangle-free graphs with global independence number `α(G) ≤ s` to triangle-free graphs containing
an independent `s`-set `A` with `α(G - A) ≤ s` whose high-degree set
`Z = {v ∈ V(G) \ A : deg(v) > s}` satisfies an independent-subset matchability condition outside a
reserved core `Q ⊆ V(G) \ (A ∪ Z)` of size `|Q| ≥ 3s - n`. This strengthened pentagon inequality
serves as a key structural ingredient in the analysis of `s ∈ [3n / 8, 2n / 5]` in later sections.

## Main declarations

* `Papers.arxiv_2001_11474.not_exists_isRamseyTuranExtremal_symmetrized_cores_three_one`:
  boundary disproof of the unrepaired Lemma 2.9 at `(n, s) = (3, 1)` where `s ∈ [n / 3, n / 2]`
  holds but `R(3, 2) = 3` makes the extremal family `ℰ(3, 1)` empty.
* `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Icc`: sharp
  repaired real-interval Lemma 2.9 (Eq. (2.1)) on `s ∈ [n / 3, n / 2]` given nonemptiness of the
  admissible `(K_3, s)`-Ramsey–Turán class.
* `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Ioc`:
  unconditional real-interval Lemma 2.9 on `s ∈ (n / 3, n / 2]`.
* `Papers.arxiv_2001_11474.card_edgeFinset_le_pentagon_of_mem_Icc`: Lemma 3.1, pentagon
  edge-count bound `e(G) ≤ n^2 - 4ns + 5s^2` from an `s`-set `A` of degree `≤ s` and a disjoint
  core `A'` of size `≥ 3s - n` with neighbor set equal to `A`.
* `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_single_core_of_mem_Icc`: unconditional
  single-core extremal representative (Eq. (3.1)) for all `n ≥ 0` and `s ∈ [2n / 5, n / 2]`.
* `Papers.arxiv_2001_11474.exists_mem_neighborSet_ne_of_andrasfaiQuad_two_lt`: Eq. (3.2) core
  strictness (`Q' ≠ Q`) for any configuration exceeding `g_2(n, s)`.
* `Papers.arxiv_2001_11474.genZykovSymm_singleton_step_of_indepNum_compl_lt`: Claim 3.3
  constructive single-vertex Zykov symmetrisation step when `α(G - A) < s`, preserving all
  hypotheses of Proposition 3.2 without decreasing `e(G)` while strictly enlarging the core
  `{q ∈ Q : N(q) = A}`.
* `Papers.arxiv_2001_11474.card_edgeFinset_le_andrasfaiQuad_two_of_isMatchableInto`: integer-form
  strengthened Andrásfai pentagon bound `e(G) ≤ g_2(n, s)` under `n ≤ 3s` and `2s ≤ n`.
* `Papers.arxiv_2001_11474.card_edgeFinset_le_pentagon_of_isMatchableInto`: Proposition 3.2,
  strengthened Andrásfai pentagon bound `e(G) ≤ n^2 - 4ns + 5s^2` on `s ∈ [n / 3, n / 2]`.
* `Papers.arxiv_2001_11474.card_edgeFinset_le_pentagon_of_indepNum_eq`: specialization of
  Proposition 3.2 to triangle-free graphs with `α(G) = s` (`Z = ∅`), recovering
  `e(G) ≤ n^2 - 4ns + 5s^2`.
* `Papers.arxiv_2001_11474.exists_fin_seven_strengthened_andrasfai_witness`: concrete non-vacuity
  and sharpness witness on `Fin 7` at `s = 3` (`3s - n = 2 > 0`) with `α(G) = 4 > s`, nonempty
  high-degree set `Z = {5}`, and exact equality `e(G) = 10 = 7^2 - 4 · 7 · 3 + 5 · 3^2`.

## Source correspondence

* Lemma 2.9 (Eq. (2.1), `main.tex` lines 1160–1188) —
  `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Icc`,
  `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Ioc`,
  `Papers.arxiv_2001_11474.not_exists_isRamseyTuranExtremal_symmetrized_cores_three_one`.
* Lemma 3.1 (`main.tex` lines 1209–1234) —
  `Papers.arxiv_2001_11474.card_edgeFinset_le_pentagon_of_mem_Icc`.
* Proof of Theorem 1.1 (Eq. (3.1), `main.tex` lines 1240–1259) —
  `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_single_core_of_mem_Icc`.
* Proposition 3.2 (`main.tex` lines 1267–1358) —
  `Papers.arxiv_2001_11474.card_edgeFinset_le_pentagon_of_isMatchableInto`,
  `Papers.arxiv_2001_11474.card_edgeFinset_le_andrasfaiQuad_two_of_isMatchableInto`,
  `Papers.arxiv_2001_11474.card_edgeFinset_le_pentagon_of_indepNum_eq`.
* Eq. (3.2) (`main.tex` lines 1293–1302) —
  `Papers.arxiv_2001_11474.exists_mem_neighborSet_ne_of_andrasfaiQuad_two_lt`.
* Claim 3.3 (`main.tex` lines 1309–1335) —
  `Papers.arxiv_2001_11474.genZykovSymm_singleton_step_of_indepNum_compl_lt`.

## Formalization notes

* **Lemma 2.9 (`main.tex` lines 1160–1169)**: The source states Lemma 2.9 for all integers
  `n ≥ 0` and `s ∈ [n / 3, n / 2]`, including the Ramsey-empty boundary point `(n, s) = (3, 1)`
  on the lower endpoint `s = n / 3`. At `(n, s) = (3, 1)`, `1 ∈ [1, 3 / 2]`, yet `R(3, 2) = 3`
  implies that no triangle-free graph on `3` vertices has independence number at most `1`, so
  `ℰ(3, 1) = ∅` (the proof begins at `main.tex` line 1172 with "Let `G' ∈ ℰ(n, s)`"). We prove
  the `(3, 1)` boundary disproof in
  `Papers.arxiv_2001_11474.not_exists_isRamseyTuranExtremal_symmetrized_cores_three_one`, the
  sharp closed-interval theorem assuming admissibility in
  `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Icc`, and the
  unconditional half-open theorem on `s ∈ (n / 3, n / 2]` (via Andrásfai blow-ups from Fact 1.5
  and balanced complete bipartite graphs for `s = n / 2`) in
  `Papers.arxiv_2001_11474.exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Ioc`. See
  `README.md#formalization-notes` for details, including both downstream applications (Theorem 1.1
  and Theorem 3.9).
-/

@[expose] public section

namespace Papers.arxiv_2001_11474

open SimpleGraph

/-! ### 1. Double-Symmetrised Extremal Cores and Pentagon Core Bound -/

section TwoSymmetrizedCoresAndPentagon

/-- Boundary counterexample at `(n, s) = (3, 1)` on `Fin 3`: `s = 1` belongs to
`[n / 3, n / 2] = [1, 3 / 2]`, yet no triangle-free Ramsey–Turán extremal graph `G ∈ ℰ(3, 1)`
exists because `R(3, 2) = 3`. -/
theorem not_exists_isRamseyTuranExtremal_symmetrized_cores_three_one :
    (1 : ℝ) ∈ Set.Icc ((1 / 3 : ℝ) * Fintype.card (Fin 3))
      ((1 / 2 : ℝ) * Fintype.card (Fin 3)) ∧
    ¬ ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (A B A' B' : Finset (Fin 3)),
      G.IsRamseyTuranExtremal 3 1 ∧
      Disjoint A B ∧
      G.IsIndepSet (A : Set (Fin 3)) ∧
      G.IsIndepSet (B : Set (Fin 3)) ∧
      A.card = 1 ∧ B.card = 1 ∧
      A' ⊆ B ∧ B' ⊆ A ∧
      A'.card = 3 * 1 - Fintype.card (Fin 3) ∧
      B'.card = 3 * 1 - Fintype.card (Fin 3) ∧
      (∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b) := by
  refine ⟨by rw [Fintype.card_fin]; norm_num, ?_⟩
  rintro ⟨G, inst, _, _, _, _, hG, _⟩
  exact not_exists_isRamseyTuranExtremal_three_fin_three_one ⟨G, inst, hG⟩

/-- For a finite vertex type `V` with `n = Fintype.card V` and an integer `s ∈ [n / 3, n / 2]`
such that at least one triangle-free graph on `V` has independence number at most `s`, there exists
an extremal graph `G ∈ ℰ(n, s)` containing disjoint independent `s`-sets `A` and `B` and subsets
`A' ⊆ B`, `B' ⊆ A` of size `3s - n` such that `K(A', A) ∪ K(B', B) ⊆ E(G)`. -/
theorem exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Icc
    {V : Type*} [Fintype V] {s : ℕ}
    (hs : (s : ℝ) ∈ Set.Icc ((1 / 3 : ℝ) * Fintype.card V)
      ((1 / 2 : ℝ) * Fintype.card V))
    (hne : ∃ G₀ : SimpleGraph V, G₀.CliqueFree 3 ∧ G₀.indepNum ≤ s) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (A B A' B' : Finset V),
      G.IsRamseyTuranExtremal 3 s ∧
      Disjoint A B ∧
      G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (B : Set V) ∧
      A.card = s ∧ B.card = s ∧
      A' ⊆ B ∧ B' ⊆ A ∧
      A'.card = 3 * s - Fintype.card V ∧
      B'.card = 3 * s - Fintype.card V ∧
      (∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b) := by
  rcases hs with ⟨hlo, hhi⟩
  have h3s : Fintype.card V ≤ 3 * s :=
    by exact_mod_cast (by push_cast; linarith : (Fintype.card V : ℝ) ≤ (3 * s : ℕ))
  have h2s : 2 * s ≤ Fintype.card V :=
    by exact_mod_cast (by push_cast; linarith : ((2 * s : ℕ) : ℝ) ≤ Fintype.card V)
  exact exists_isRamseyTuranExtremal_three_symmetrized h3s h2s hne

/-- Unconditional double-symmetrised extremal core existence on the half-open interval
`s ∈ (n / 3, n / 2]`: when `(1 / 3) * n < s`, the admissible class is automatically nonempty via
blow-ups of Andrásfai graphs `Γ_k` (Fact 1.5, for `s < n / 2`) and balanced complete bipartite
graphs (for `s = n / 2`), so no nonemptiness hypothesis is needed. -/
theorem exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Ioc
    {V : Type*} [Fintype V] {s : ℕ}
    (hs : (s : ℝ) ∈ Set.Ioc ((1 / 3 : ℝ) * Fintype.card V)
      ((1 / 2 : ℝ) * Fintype.card V)) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (A B A' B' : Finset V),
      G.IsRamseyTuranExtremal 3 s ∧
      Disjoint A B ∧
      G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (B : Set V) ∧
      A.card = s ∧ B.card = s ∧
      A' ⊆ B ∧ B' ⊆ A ∧
      A'.card = 3 * s - Fintype.card V ∧
      B'.card = 3 * s - Fintype.card V ∧
      (∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b) := by
  rcases hs with ⟨hlo, hhi⟩
  have hn3s : Fintype.card V < 3 * s :=
    by exact_mod_cast (by push_cast; linarith : (Fintype.card V : ℝ) < (3 * s : ℕ))
  exact exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Icc ⟨hlo.le, hhi⟩
    (exists_cliqueFree_three_indepNum_le_of_lt_three_mul (Or.inl hn3s))

/-- For a triangle-free graph `G` on `n = Fintype.card V` vertices and `s ∈ [n / 3, n / 2]`, if
`A` and `A'` are disjoint sets with `|A| = s`, `|A'| ≥ 3s - n`, `deg(a) ≤ s` for all `a ∈ A`, and
`N(a') = A` for all `a' ∈ A'`, then `e(G) ≤ n^2 - 4ns + 5s^2`. -/
theorem card_edgeFinset_le_pentagon_of_mem_Icc
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {A A' : Finset V}
    (hs : (s : ℝ) ∈ Set.Icc ((1 / 3 : ℝ) * Fintype.card V)
      ((1 / 2 : ℝ) * Fintype.card V))
    (hcf : G.CliqueFree 3)
    (hdisj : Disjoint A A')
    (hA_card : A.card = s)
    (hA'_card : 3 * s - Fintype.card V ≤ A'.card)
    (hdegA : ∀ a ∈ A, G.degree a ≤ s)
    (hNA' : ∀ a' ∈ A', G.neighborSet a' = (A : Set V)) :
    (G.edgeFinset.card : ℤ) ≤
      (Fintype.card V : ℤ) ^ 2 - 4 * Fintype.card V * s + 5 * (s : ℤ) ^ 2 := by
  classical
  rcases hs with ⟨hlo, hhi⟩
  have h3s : Fintype.card V ≤ 3 * s :=
    by exact_mod_cast (by push_cast; linarith : (Fintype.card V : ℝ) ≤ (3 * s : ℕ))
  have h2s : 2 * s ≤ Fintype.card V :=
    by exact_mod_cast (by push_cast; linarith : ((2 * s : ℕ) : ℝ) ≤ Fintype.card V)
  have hN_fin : ∀ a' ∈ A', G.neighborFinset a' = A := by
    intro a' ha'
    rw [← Finset.coe_inj, coe_neighborFinset, hNA' a' ha']
  exact card_edgeFinset_le_pentagon_of_neighborFinset_eq
    h3s h2s hcf hdisj hA_card hA'_card hdegA hN_fin

/-- Unconditional single-core extremal configuration on `[2n / 5, n / 2]`: for every finite vertex
type `V` (`n = Fintype.card V`) and every `s ∈ [2n / 5, n / 2]`, there exists an extremal graph
`G ∈ ℰ(n, s)` containing disjoint independent sets `A` and `A'` with `|A| = s`, `|A'| = 3s - n`,
`N(a') = A` for all `a' ∈ A'`, and `K(A', A) ⊆ E(G)`. -/
theorem exists_isRamseyTuranExtremal_single_core_of_mem_Icc
    {V : Type*} [Fintype V] {s : ℕ}
    (hs : (s : ℝ) ∈ Set.Icc ((2 / 5 : ℝ) * Fintype.card V)
      ((1 / 2 : ℝ) * Fintype.card V)) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (A A' : Finset V),
      G.IsRamseyTuranExtremal 3 s ∧
      Disjoint A A' ∧
      G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (A' : Set V) ∧
      A.card = s ∧
      A'.card = 3 * s - Fintype.card V ∧
      (∀ a' ∈ A', G.neighborSet a' = (A : Set V)) ∧
      (∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a) := by
  rcases hs with ⟨hlo, hhi⟩
  have hlo3 : (1 / 3 : ℝ) * Fintype.card V ≤ s := by
    have hn_nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    linarith
  have hne : ∃ G₀ : SimpleGraph V, G₀.CliqueFree 3 ∧ G₀.indepNum ≤ s := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
    · refine ⟨⊥, cliqueFree_bot (by omega), ?_⟩
      obtain ⟨I, _, hI_card⟩ := (⊥ : SimpleGraph V).exists_isNIndepSet_indepNum
      have hle_univ : I.card ≤ Fintype.card V := Finset.card_le_univ I
      omega
    · have hn_pos_R : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn_pos
      have hn3s : Fintype.card V < 3 * s :=
        by exact_mod_cast (by push_cast; linarith : (Fintype.card V : ℝ) < (3 * s : ℕ))
      exact exists_cliqueFree_three_indepNum_le_of_lt_three_mul (Or.inl hn3s)
  obtain ⟨G, inst, A, B, A', _, hG, hAB, hA_ind, hB_ind, hA_card, _, hA'B, _, hA'_card, _,
    hadjA', _⟩ := exists_isRamseyTuranExtremal_symmetrized_cores_of_mem_Icc ⟨hlo3, hhi⟩ hne
  obtain ⟨hG_cf, hG_ind_le, _⟩ := isRamseyTuranExtremal_iff.mp hG
  refine ⟨G, inst, A, A', hG, hAB.mono_right hA'B, hA_ind,
    hB_ind.mono (Finset.coe_subset.mpr hA'B), hA_card, hA'_card, ?_, hadjA'⟩
  intro a' ha'
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun a ha ↦ hadjA' a' ha' a ha)
  by_contra hvA
  have hvA_fin : v ∉ A := hvA
  classical
  have hpair : G.IsIndepSet ((insert v A : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    intro x hx y hy hne_xy hadj_xy
    rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
    · exact hne_xy rfl
    · exact hG_cf {a', x, y}
        (is3Clique_triple_iff.mpr ⟨hv, hadjA' a' ha' y hyA, hadj_xy⟩)
    · exact hG_cf {a', y, x}
        (is3Clique_triple_iff.mpr ⟨hv, hadjA' a' ha' x hxA, hadj_xy.symm⟩)
    · exact hA_ind hxA hyA hne_xy hadj_xy
  have hle := hpair.card_le_indepNum.trans hG_ind_le
  rw [Finset.card_insert_of_notMem hvA_fin, hA_card] at hle
  omega

end TwoSymmetrizedCoresAndPentagon

/-! ### 2. Strengthened Andrásfai Pentagon Inequality -/

section StrengthenedAndrasfai

private lemma degree_le_indepNum_induce_compl_of_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    (hcf : G.CliqueFree 3) (hA_ind : G.IsIndepSet (A : Set V)) {a : V} (ha : a ∈ A) :
    G.degree a ≤ (G.induce (A : Set V)ᶜ).indepNum := by
  rw [← G.card_neighborFinset_eq_degree a]
  classical
  have hN_sub : ∀ v ∈ G.neighborFinset a, v ∈ (A : Set V)ᶜ := by
    intro v hv hvA
    have hadj : G.Adj a v := (G.mem_neighborFinset a v).mp hv
    exact hA_ind ha hvA hadj.ne hadj
  let N_sub : Finset ↥((A : Set V)ᶜ) := (G.neighborFinset a).subtype (· ∈ (A : Set V)ᶜ)
  have hN_card : N_sub.card = (G.neighborFinset a).card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hN_sub]
  have hN_ind : (G.induce (A : Set V)ᶜ).IsIndepSet (N_sub : Set ↥((A : Set V)ᶜ)) := by
    intro x hx y hy _ hadj
    have hadj_ax : G.Adj a x.1 := (G.mem_neighborFinset a x.1).mp (Finset.mem_subtype.mp hx)
    have hadj_ay : G.Adj a y.1 := (G.mem_neighborFinset a y.1).mp (Finset.mem_subtype.mp hy)
    exact hcf {a, x.1, y.1} (is3Clique_triple_iff.mpr ⟨hadj_ax, hadj_ay, hadj⟩)
  rw [← hN_card]
  exact hN_ind.card_le_indepNum

private lemma indepNum_induce_compl_genZykovSymm_singleton_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {A : Finset V} {q : V} (hqA : q ∉ A) :
    ((G.genZykovSymm (A : Set V) ({q} : Set V)).induce (A : Set V)ᶜ).indepNum ≤
      (G.induce (A : Set V)ᶜ).indepNum + 1 := by
  classical
  let W : Type _ := ↥((A : Set V)ᶜ)
  let H : SimpleGraph W := G.induce (A : Set V)ᶜ
  let H' : SimpleGraph W := (G.genZykovSymm (A : Set V) ({q} : Set V)).induce (A : Set V)ᶜ
  obtain ⟨I, hI_ind, hI_card⟩ := H'.exists_isNIndepSet_indepNum
  rw [← hI_card]
  let q_W : W := ⟨q, hqA⟩
  let J : Finset W := I.erase q_W
  have hJ_ind : H.IsIndepSet (J : Set W) := by
    intro x hx y hy hne hadj
    have hx' : x ≠ q_W ∧ x ∈ I := Finset.mem_erase.mp hx
    have hy' : y ≠ q_W ∧ y ∈ I := Finset.mem_erase.mp hy
    have hx_not : x ∉ Subtype.val ⁻¹' ({q} : Set V) := fun h ↦
      hx'.1 (Subtype.ext (Set.mem_singleton_iff.mp h))
    have hy_not : y ∉ Subtype.val ⁻¹' ({q} : Set V) := fun h ↦
      hy'.1 (Subtype.ext (Set.mem_singleton_iff.mp h))
    have hadj' : H'.Adj x y := by
      rw [show H' = H.isolateSet (Subtype.val ⁻¹' ({q} : Set V)) from
        induce_compl_genZykovSymm G (A : Set V) ({q} : Set V), isolateSet_adj]
      exact ⟨hx_not, hy_not, hadj⟩
    exact hI_ind hx'.2 hy'.2 hne hadj'
  have hcard_le : I.card ≤ J.card + 1 := by
    by_cases hqI : q_W ∈ I
    · exact (Finset.card_erase_add_one hqI).symm.le
    · rw [show J = I from Finset.erase_eq_of_notMem hqI]
      exact Nat.le_succ _
  exact hcard_le.trans (Nat.add_le_add_right hJ_ind.card_le_indepNum 1)

private lemma exists_maxMatching_induce_compl {V : Type*}
    {G : SimpleGraph V} {A : Finset V}
    {B_H : Finset ↥((A : Set V)ᶜ)}
    (hB_disj : Disjoint A (B_H.map (Function.Embedding.subtype _)))
    {M : G.Subgraph}
    (hM : M.IsMaxBipartiteMatchingBetween
      (((A : Set V) ∪ ((B_H.map (Function.Embedding.subtype _)) : Set V))ᶜ)
      (((B_H.map (Function.Embedding.subtype _)) : Set V))) :
    ∃ M_H : (G.induce (A : Set V)ᶜ).Subgraph,
      M_H.verts = Subtype.val ⁻¹' M.verts ∧
      M_H.IsMaxBipartiteMatchingBetween
        ((B_H : Set ↥((A : Set V)ᶜ))ᶜ) (B_H : Set ↥((A : Set V)ᶜ)) := by
  let W : Type _ := ↥((A : Set V)ᶜ)
  let H : SimpleGraph W := G.induce (A : Set V)ᶜ
  set B : Finset V := B_H.map (Function.Embedding.subtype _)
  have hmem_B : ∀ x : W, x.1 ∈ (B : Set V) ↔ x ∈ (B_H : Set W) := by
    intro x
    simp only [B, Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    refine ⟨fun ⟨v, hvA, hvB, hvx⟩ ↦ ?_, fun hx ↦ ⟨x.1, x.2, hx, rfl⟩⟩
    have h_eq : (⟨v, hvA⟩ : W) = x := Subtype.ext hvx
    exact h_eq ▸ hvB
  have hB_sub_Ac : (B : Set V) ⊆ (A : Set V)ᶜ :=
    Set.disjoint_right.mp (Finset.disjoint_coe.mpr hB_disj)
  have hMB := hM.isBipartiteMatchingBetween
  have hM_verts_sub : M.verts ⊆ (A : Set V)ᶜ := fun v hv ↦
    (hMB.verts_subset hv).elim (fun hvAB hvA ↦ hvAB (Or.inl hvA)) (fun hvB ↦ hB_sub_Ac hvB)
  let M_H : H.Subgraph :=
    { verts := Subtype.val ⁻¹' M.verts
      Adj := fun x y ↦ M.Adj x.1 y.1
      adj_sub := fun h ↦ M.adj_sub h
      edge_vert := fun h ↦ h.fst_mem
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hMH_bip : M_H.IsBipartiteMatchingBetween (B_H : Set W)ᶜ (B_H : Set W) := by
    refine ⟨disjoint_compl_left, ?_, fun x _ ↦ (em (x ∈ (B_H : Set W))).symm, ?_⟩
    · intro x hx
      obtain ⟨v, hxv, hv_uniq⟩ := hMB.isMatching hx
      exact ⟨⟨v, hM_verts_sub hxv.snd_mem⟩, hxv, fun y hy ↦ Subtype.ext (hv_uniq y.1 hy)⟩
    · intro x y hxy
      rcases hMB.mem_of_adj hxy with ⟨hxAB, hyB⟩ | ⟨hxB, hyAB⟩
      · exact Or.inl ⟨fun hxBH ↦ hxAB (Or.inr ((hmem_B x).mpr hxBH)), (hmem_B y).mp hyB⟩
      · exact Or.inr ⟨(hmem_B x).mp hxB, fun hyBH ↦ hyAB (Or.inr ((hmem_B y).mpr hyBH))⟩
  have hMH_card : M_H.edgeSet.ncard = M.edgeSet.ncard := by
    rw [← hMH_bip.ncard_verts_inter_right, ← hMB.ncard_verts_inter_right,
      ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ (A : Set V)ᶜ)))]
    congr 1; ext v
    simp only [M_H, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨x, ⟨hxM, hxBH⟩, hxv⟩ ↦ hxv ▸ ⟨hxM, (hmem_B x).mpr hxBH⟩, ?_⟩
    rintro ⟨hvM, hvB⟩
    exact ⟨⟨v, hM_verts_sub hvM⟩, ⟨hvM, (hmem_B ⟨v, hM_verts_sub hvM⟩).mp hvB⟩, rfl⟩
  refine ⟨M_H, rfl, hMH_bip, fun N_H hNH ↦ ?_⟩
  let N_G : G.Subgraph :=
    { verts := Subtype.val '' N_H.verts
      Adj := fun u v ↦ ∃ (hu : u ∈ (A : Set V)ᶜ) (hv : v ∈ (A : Set V)ᶜ),
        N_H.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := by rintro _ _ ⟨_, _, h⟩; exact N_H.adj_sub h
      edge_vert := by rintro u _ ⟨hu, _, h⟩; exact ⟨⟨u, hu⟩, h.fst_mem, rfl⟩
      symm := ⟨by rintro _ _ ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩⟩ }
  have hdisj_AB_B : Disjoint ((A : Set V) ∪ (B : Set V))ᶜ (B : Set V) :=
    disjoint_compl_left.mono_left (Set.compl_subset_compl.mpr Set.subset_union_right)
  have hNG_bip : N_G.IsBipartiteMatchingBetween ((A : Set V) ∪ (B : Set V))ᶜ (B : Set V) := by
    refine ⟨hdisj_AB_B, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hxy, hy_uniq⟩ := hNH.isMatching hx
      refine ⟨y.1, ⟨x.2, y.2, hxy⟩, ?_⟩
      rintro v ⟨_, hv, hxv⟩
      exact congrArg Subtype.val (hy_uniq ⟨v, hv⟩ hxv)
    · rintro _ ⟨x, hx, rfl⟩
      rcases hNH.verts_subset hx with hxBc | hxB
      · exact Or.inl fun h ↦ h.elim x.2 fun hB' ↦ hxBc ((hmem_B x).mp hB')
      · exact Or.inr ((hmem_B x).mpr hxB)
    · rintro u v ⟨hu, hv, huv⟩
      rcases hNH.mem_of_adj huv with ⟨huBc, hvB⟩ | ⟨huB, hvBc⟩
      · exact Or.inl ⟨fun h ↦ h.elim hu fun hB' ↦ huBc ((hmem_B ⟨u, hu⟩).mp hB'),
          (hmem_B ⟨v, hv⟩).mpr hvB⟩
      · exact Or.inr ⟨(hmem_B ⟨u, hu⟩).mpr huB,
          fun h ↦ h.elim hv fun hB' ↦ hvBc ((hmem_B ⟨v, hv⟩).mp hB')⟩
  have hNG_card : N_H.edgeSet.ncard = N_G.edgeSet.ncard := by
    rw [← hNH.ncard_verts_inter_right, ← hNG_bip.ncard_verts_inter_right,
      ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ (A : Set V)ᶜ)))]
    congr 1; ext v
    simp only [N_G, Set.mem_image, Set.mem_inter_iff]
    exact ⟨fun ⟨x, ⟨hxN, hxBH⟩, hxv⟩ ↦ hxv ▸ ⟨⟨x, hxN, rfl⟩, (hmem_B x).mpr hxBH⟩,
      fun ⟨⟨x, hxN, hxv⟩, hvB⟩ ↦ ⟨x, ⟨hxN, (hmem_B x).mp (hxv.symm ▸ hvB)⟩, hxv⟩⟩
  rw [hMH_card, hNG_card]
  exact hM.ncard_edgeSet_le hNG_bip

/-- If a triangle-free graph `G` on `n = Fintype.card V` vertices (`n ≤ 3s`, `2s ≤ n`) with an
independent `s`-set `A` satisfying `α(G - A) ≤ s` and a disjoint set `Q` of size `|Q| ≥ 3s - n`
has `e(G) > g_2(n, s)`, then `Q' = {q ∈ Q : N(q) = A}` cannot equal `Q`, i.e. there exists
`q ∈ Q` with `G.neighborSet q ≠ A`. -/
theorem exists_mem_neighborSet_ne_of_andrasfaiQuad_two_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A Q : Finset V}
    (h3s : Fintype.card V ≤ 3 * s)
    (h2s : 2 * s ≤ Fintype.card V)
    (hcf : G.CliqueFree 3)
    (hA_ind : G.IsIndepSet (A : Set V))
    (hA_card : A.card = s)
    (hGA_indep : (G.induce (A : Set V)ᶜ).indepNum ≤ s)
    (hQ_disj : Disjoint A Q)
    (hQ_card : 3 * s - Fintype.card V ≤ Q.card)
    (hgt : andrasfaiQuad 2 (Fintype.card V) s < (G.edgeFinset.card : ℤ)) :
    ∃ q ∈ Q, G.neighborSet q ≠ (A : Set V) := by
  by_contra! hall
  classical
  have hdegA : ∀ a ∈ A, G.degree a ≤ s := fun a ha ↦
    (degree_le_indepNum_induce_compl_of_mem hcf hA_ind ha).trans hGA_indep
  have hNQ : ∀ q ∈ Q, G.neighborFinset q ⊆ A := by
    intro q hq v hv
    have hv' : v ∈ G.neighborSet q := (mem_neighborSet G q v).mpr ((G.mem_neighborFinset q v).mp hv)
    rwa [hall q hq, Finset.mem_coe] at hv'
  have hle := card_edgeFinset_le_andrasfaiQuad_two h3s h2s hcf hQ_disj hA_card hQ_card hdegA hNQ
  omega

/-- Constructive single-vertex Zykov symmetrisation step: when `α(G - A) < s` and `q ∈ Q`,
replacing `G` by `G* = G.genZykovSymm A {q}` preserves triangle-freeness, `IsIndepSet A`,
`α(G* - A) ≤ s`, `Q ⊆ V \ (A ∪ Z(G*))`, and the independent-subset matchability condition for
`Z(G*)`, does not decrease `e(G)`, and sets `N_{G*}(q) = A` while retaining every previous core
vertex `p ∈ Q` with `N_G(p) = A`. -/
theorem genZykovSymm_singleton_step_of_indepNum_compl_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A Q : Finset V} {q : V}
    (hcf : G.CliqueFree 3)
    (hA_ind : G.IsIndepSet (A : Set V))
    (hA_card : A.card = s)
    (hGA_lt : (G.induce (A : Set V)ᶜ).indepNum < s)
    (hQ_sub : (Q : Set V) ⊆ ((A : Set V) ∪ {v : V | v ∉ A ∧ s < G.degree v})ᶜ)
    (hmatch : ∀ Z' : Set V, Z' ⊆ {v : V | v ∉ A ∧ s < G.degree v} →
      G.IsIndepSet Z' → G.IsMatchableInto Z' ((A : Set V) ∪ Z' ∪ (Q : Set V))ᶜ)
    (hq_mem : q ∈ Q)
    [DecidableRel (G.genZykovSymm (A : Set V) ({q} : Set V)).Adj] :
    let G' := G.genZykovSymm (A : Set V) ({q} : Set V)
    G'.CliqueFree 3 ∧
      G.edgeFinset.card ≤ G'.edgeFinset.card ∧
      G'.IsIndepSet (A : Set V) ∧
      (G'.induce (A : Set V)ᶜ).indepNum ≤ s ∧
      (Q : Set V) ⊆ ((A : Set V) ∪ {v : V | v ∉ A ∧ s < G'.degree v})ᶜ ∧
      (∀ Z' : Set V, Z' ⊆ {v : V | v ∉ A ∧ s < G'.degree v} →
        G'.IsIndepSet Z' → G'.IsMatchableInto Z' ((A : Set V) ∪ Z' ∪ (Q : Set V))ᶜ) ∧
      G'.neighborSet q = (A : Set V) ∧
      (∀ p ∈ Q, G.neighborSet p = (A : Set V) → G'.neighborSet p = (A : Set V)) := by
  dsimp only
  have hq_compl : q ∈ ((A : Set V) ∪ {v : V | v ∉ A ∧ s < G.degree v})ᶜ := hQ_sub hq_mem
  have hq_not_A : q ∉ A := fun hqA ↦ hq_compl (Or.inl hqA)
  have hq_deg : G.degree q ≤ s := by
    by_contra! hgt
    exact hq_compl (Or.inr ⟨hq_not_A, hgt⟩)
  have hAq_disj : Disjoint (A : Set V) ({q} : Set V) :=
    Set.disjoint_singleton_right.mpr hq_not_A
  have hcf' : (G.genZykovSymm (A : Set V) ({q} : Set V)).CliqueFree 3 :=
    hcf.genZykovSymm_three hAq_disj hA_ind
  have hA_ind' : (G.genZykovSymm (A : Set V) ({q} : Set V)).IsIndepSet (A : Set V) :=
    hA_ind.genZykovSymm_left hAq_disj
  have hind' : ((G.genZykovSymm (A : Set V) ({q} : Set V)).induce (A : Set V)ᶜ).indepNum ≤ s :=
    (indepNum_induce_compl_genZykovSymm_singleton_le hq_not_A).trans hGA_lt
  have hNq : (G.genZykovSymm (A : Set V) ({q} : Set V)).neighborSet q = (A : Set V) :=
    neighborSet_genZykovSymm_of_mem_right hAq_disj (Set.mem_singleton q)
  have hedge_le : G.edgeFinset.card ≤
      (G.genZykovSymm (A : Set V) ({q} : Set V)).edgeFinset.card := by
    classical
    have hdisj_fin : Disjoint A ({q} : Finset V) := Finset.disjoint_singleton_right.mpr hq_not_A
    have hdeg_fin : ∀ b ∈ ({q} : Finset V), G.degree b ≤ A.card := by
      intro b hb
      rw [Finset.mem_singleton.mp hb, hA_card]
      exact hq_deg
    have hle := card_edgeFinset_le_genZykovSymm hdisj_fin hdeg_fin
    convert hle; simp
  have hdeg_q' : (G.genZykovSymm (A : Set V) ({q} : Set V)).degree q = s := by
    classical
    rw [← (G.genZykovSymm (A : Set V) ({q} : Set V)).card_neighborFinset_eq_degree q]
    have hNf : (G.genZykovSymm (A : Set V) ({q} : Set V)).neighborFinset q = A := by
      rw [← Finset.coe_inj, coe_neighborFinset, hNq]
    rw [hNf, hA_card]
  have hadj_outside : ∀ {v u : V}, v ∉ A → v ≠ q →
      ((G.genZykovSymm (A : Set V) ({q} : Set V)).Adj v u ↔ u ≠ q ∧ G.Adj v u) := by
    intro v u hvA hvq
    rw [genZykovSymm_adj_of_disjoint hAq_disj]
    simp [Set.mem_singleton_iff, hvA, hvq]
  have hdeg_le_outside : ∀ {v : V}, v ∉ A → v ≠ q →
      (G.genZykovSymm (A : Set V) ({q} : Set V)).degree v ≤ G.degree v := by
    intro v hvA hvq
    classical
    rw [← (G.genZykovSymm (A : Set V) ({q} : Set V)).card_neighborFinset_eq_degree v,
      ← G.card_neighborFinset_eq_degree v]
    refine Finset.card_le_card fun u hu ↦ ?_
    have hadj' := ((G.genZykovSymm (A : Set V) ({q} : Set V)).mem_neighborFinset v u).mp hu
    exact (G.mem_neighborFinset v u).mpr ((hadj_outside hvA hvq).mp hadj').2
  have hZ_sub :
      {v : V | v ∉ A ∧ s < (G.genZykovSymm (A : Set V) ({q} : Set V)).degree v} ⊆
        {v : V | v ∉ A ∧ s < G.degree v} := by
    rintro v ⟨hvA, hlt'⟩
    have hvq : v ≠ q := by rintro rfl; omega
    exact ⟨hvA, hlt'.trans_le (hdeg_le_outside hvA hvq)⟩
  have hQ_sub' :
      (Q : Set V) ⊆
        ((A : Set V) ∪
          {v : V | v ∉ A ∧ s < (G.genZykovSymm (A : Set V) ({q} : Set V)).degree v})ᶜ :=
    hQ_sub.trans (Set.compl_subset_compl.mpr (Set.union_subset_union_right _ hZ_sub))
  have hmatch' : ∀ Z' : Set V,
      Z' ⊆ {v : V | v ∉ A ∧ s < (G.genZykovSymm (A : Set V) ({q} : Set V)).degree v} →
      (G.genZykovSymm (A : Set V) ({q} : Set V)).IsIndepSet Z' →
      (G.genZykovSymm (A : Set V) ({q} : Set V)).IsMatchableInto Z'
        ((A : Set V) ∪ Z' ∪ (Q : Set V))ᶜ := by
    intro Z' hZ'_sub hZ'_ind'
    have hZ'_G : Z' ⊆ {v : V | v ∉ A ∧ s < G.degree v} := hZ'_sub.trans hZ_sub
    have hq_not_Z' : q ∉ Z' := fun hqZ' ↦ (hZ'_G hqZ').2.not_ge hq_deg
    have hZ'_disj_q : Disjoint Z' ({q} : Set V) := Set.disjoint_singleton_right.mpr hq_not_Z'
    have hZ'_ind_G : G.IsIndepSet Z' :=
      hZ'_ind'.of_genZykovSymm_of_disjoint_right hZ'_disj_q
    obtain ⟨hdisj_target, f, hf_maps, hf_inj, hf_adj⟩ :=
      (isMatchableInto_iff_exists_injOn).mp (hmatch Z' hZ'_G hZ'_ind_G)
    refine (isMatchableInto_iff_exists_injOn).mpr ⟨hdisj_target, f, hf_maps, hf_inj, fun z hz ↦ ?_⟩
    have hzq : z ≠ q := fun h ↦ hq_not_Z' (h ▸ hz)
    have hfz_compl := hf_maps hz
    have hfz_ne_q : f z ≠ q := fun h ↦ hfz_compl (Or.inr (h ▸ hq_mem))
    exact (genZykovSymm_adj_of_disjoint hAq_disj).mpr
      (Or.inl ⟨Set.notMem_singleton_iff.mpr hzq, Set.notMem_singleton_iff.mpr hfz_ne_q,
        hf_adj z hz⟩)
  have hcore_keep : ∀ p ∈ Q, G.neighborSet p = (A : Set V) →
      (G.genZykovSymm (A : Set V) ({q} : Set V)).neighborSet p = (A : Set V) := by
    intro p hp hNp
    by_cases hpq : p = q
    · exact hpq ▸ hNq
    · have hp_not_A : p ∉ A := fun hpA ↦ (hQ_sub hp) (Or.inl hpA)
      ext u
      rw [mem_neighborSet, hadj_outside hp_not_A hpq, ← mem_neighborSet, hNp, Finset.mem_coe]
      exact ⟨fun h ↦ h.2, fun huA ↦ ⟨fun huq ↦ hq_not_A (huq ▸ huA), huA⟩⟩
  exact ⟨hcf', hedge_le, hA_ind', hind', hQ_sub', hmatch', hNq, hcore_keep⟩

/-- Strengthened Andrásfai pentagon inequality in integer `andrasfaiQuad 2` form: for a finite
triangle-free graph `G` on `n = Fintype.card V` vertices with `n ≤ 3s` and `2s ≤ n`, if `A` is an
independent `s`-set with `α(G - A) ≤ s`, `Q ⊆ V \ (A ∪ Z)` has size `|Q| ≥ 3s - n` where
`Z = {v ∈ V \ A : deg(v) > s}`, and every independent subset `Z' ⊆ Z` is matchable into
`V \ (A ∪ Z' ∪ Q)`, then `e(G) ≤ g_2(n, s)`. -/
theorem card_edgeFinset_le_andrasfaiQuad_two_of_isMatchableInto {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A Q : Finset V}
    (h3s : Fintype.card V ≤ 3 * s)
    (h2s : 2 * s ≤ Fintype.card V)
    (hcf : G.CliqueFree 3)
    (hA_ind : G.IsIndepSet (A : Set V))
    (hA_card : A.card = s)
    (hGA_indep : (G.induce (A : Set V)ᶜ).indepNum ≤ s)
    (hQ_sub : (Q : Set V) ⊆ ((A : Set V) ∪ {v : V | v ∉ A ∧ s < G.degree v})ᶜ)
    (hQ_card : 3 * s - Fintype.card V ≤ Q.card)
    (hmatch : ∀ Z' : Set V, Z' ⊆ {v : V | v ∉ A ∧ s < G.degree v} →
      G.IsIndepSet Z' → G.IsMatchableInto Z' ((A : Set V) ∪ Z' ∪ (Q : Set V))ᶜ) :
    (G.edgeFinset.card : ℤ) ≤ andrasfaiQuad 2 (Fintype.card V) s := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ {G₀ : SimpleGraph V} [DecidableRel G₀.Adj],
      G₀.CliqueFree 3 →
      G₀.IsIndepSet (A : Set V) →
      (G₀.induce (A : Set V)ᶜ).indepNum ≤ s →
      (Q : Set V) ⊆ ((A : Set V) ∪ {v : V | v ∉ A ∧ s < G₀.degree v})ᶜ →
      (∀ Z' : Set V, Z' ⊆ {v : V | v ∉ A ∧ s < G₀.degree v} →
        G₀.IsIndepSet Z' → G₀.IsMatchableInto Z' ((A : Set V) ∪ Z' ∪ (Q : Set V))ᶜ) →
      (Q.filter fun q ↦ G₀.neighborSet q ≠ (A : Set V)).card ≤ k →
      (G₀.edgeFinset.card : ℤ) ≤ andrasfaiQuad 2 (Fintype.card V) s by
    exact hmain (Q.filter fun q ↦ G.neighborSet q ≠ (A : Set V)).card
      hcf hA_ind hGA_indep hQ_sub hmatch le_rfl
  intro k
  induction k with
  | zero =>
    intro G₀ _ hcf₀ hA_ind₀ hGA₀ hQ_sub₀ _ hbad₀
    have hQ_disj : Disjoint A Q :=
      Finset.disjoint_left.mpr fun a haA haQ ↦ (hQ_sub₀ haQ) (Or.inl haA)
    by_contra! hgt
    obtain ⟨q, hqQ, hq_ne⟩ := exists_mem_neighborSet_ne_of_andrasfaiQuad_two_lt
      h3s h2s hcf₀ hA_ind₀ hA_card hGA₀ hQ_disj hQ_card hgt
    have hpos : 0 < (Q.filter fun p ↦ G₀.neighborSet p ≠ (A : Set V)).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hq_ne⟩⟩
    omega
  | succ k ih =>
    intro G₀ _ hcf₀ hA_ind₀ hGA₀ hQ_sub₀ hmatch₀ hbad₀
    by_cases hbad_empty : (Q.filter fun q ↦ G₀.neighborSet q ≠ (A : Set V)).card = 0
    · have hQ_disj : Disjoint A Q :=
        Finset.disjoint_left.mpr fun a haA haQ ↦ (hQ_sub₀ haQ) (Or.inl haA)
      by_contra! hgt
      obtain ⟨q, hqQ, hq_ne⟩ := exists_mem_neighborSet_ne_of_andrasfaiQuad_two_lt
        h3s h2s hcf₀ hA_ind₀ hA_card hGA₀ hQ_disj hQ_card hgt
      have hpos : 0 < (Q.filter fun p ↦ G₀.neighborSet p ≠ (A : Set V)).card :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hq_ne⟩⟩
      omega
    · obtain ⟨q, hq_filt⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad_empty)
      obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp hq_filt
      rcases lt_or_eq_of_le hGA₀ with hGA_lt | hGA_eq
      · obtain ⟨hcf₁, hedge_le, hA_ind₁, hGA₁, hQ_sub₁, hmatch₁, hNq₁, hkeep₁⟩ :=
          genZykovSymm_singleton_step_of_indepNum_compl_lt
            hcf₀ hA_ind₀ hA_card hGA_lt hQ_sub₀ hmatch₀ hqQ
        have hsub_erase :
            Q.filter
                (fun p ↦ (G₀.genZykovSymm (A : Set V) ({q} : Set V)).neighborSet p ≠ (A : Set V)) ⊆
              (Q.filter fun p ↦ G₀.neighborSet p ≠ (A : Set V)).erase q := by
          intro p hp
          obtain ⟨hpQ, hp_ne₁⟩ := Finset.mem_filter.mp hp
          have hpq : p ≠ q := fun h ↦ hp_ne₁ (h ▸ hNq₁)
          have hp_ne₀ : G₀.neighborSet p ≠ (A : Set V) := fun h₀ ↦ hp_ne₁ (hkeep₁ p hpQ h₀)
          exact Finset.mem_erase.mpr ⟨hpq, Finset.mem_filter.mpr ⟨hpQ, hp_ne₀⟩⟩
        have hcard_lt :
            (Q.filter
              fun p ↦ (G₀.genZykovSymm (A : Set V) ({q} : Set V)).neighborSet p ≠
                (A : Set V)).card ≤ k := by
          have h1 := Finset.card_le_card hsub_erase
          have h2 := Finset.card_erase_add_one hq_filt
          omega
        exact (Nat.cast_le.mpr hedge_le).trans (ih hcf₁ hA_ind₁ hGA₁ hQ_sub₁ hmatch₁ hcard_lt)
      · -- Equal-independence case `(G₀.induce Aᶜ).indepNum = s`.
        let W : Type _ := ↥((A : Set V)ᶜ)
        let H : SimpleGraph W := G₀.induce (A : Set V)ᶜ
        obtain ⟨B_H, hBH_ind, hBH_card⟩ := H.exists_isNIndepSet_indepNum
        have hBH_s : B_H.card = s := hBH_card.trans hGA_eq
        let B : Finset V := B_H.map (Function.Embedding.subtype _)
        have hB_card : B.card = s := (Finset.card_map _).trans hBH_s
        have hAB : Disjoint A B := by
          rw [Finset.disjoint_right]
          intro b hb haA
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hb
          exact x.2 haA
        have hB_ind : G₀.IsIndepSet (B : Set V) := by
          intro u hu v hv hne hadj
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
          exact hBH_ind hx hy (Subtype.ext_iff.not.mpr hne) hadj
        set X : Set V := ((A : Set V) ∪ (B : Set V))ᶜ
        set Z : Set V := {v : V | v ∉ A ∧ s < G₀.degree v}
        set Z' : Set V := Z ∩ (B : Set V)
        have hZ'_ind : G₀.IsIndepSet Z' := hB_ind.mono Set.inter_subset_right
        have hm_raw := hmatch₀ Z' Set.inter_subset_left hZ'_ind
        have hm_X : G₀.IsMatchableInto Z' X := by
          obtain ⟨_, f, hf_maps, hf_inj, hf_adj⟩ :=
            (isMatchableInto_iff_exists_injOn).mp hm_raw
          have hdisj_Z'X : Disjoint Z' X :=
            Set.disjoint_left.mpr fun z hz hx ↦ hx (Or.inr hz.2)
          refine (isMatchableInto_iff_exists_injOn).mpr ⟨hdisj_Z'X, f, ?_, hf_inj, hf_adj⟩
          intro z hz
          have hfz := hf_maps hz
          have hadj := hf_adj z hz
          rintro (hfzA | hfzB)
          · exact hfz (Or.inl (Or.inl hfzA))
          · exact hB_ind hz.2 hfzB hadj.ne hadj
        have hdisj_BX : Disjoint (B : Set V) X :=
          Set.disjoint_left.mpr fun b hb hx ↦ hx (Or.inr hb)
        obtain ⟨M, hM_max, hZ'_M⟩ :=
          exists_isMaxBipartiteMatchingBetween_subset_verts hdisj_BX Set.inter_subset_right hm_X
        let B' : Finset V := B.filter fun b ↦ b ∉ M.verts
        let B_mat : Finset V := B.filter fun b ↦ b ∈ M.verts
        have hB'B : B' ⊆ B := Finset.filter_subset _ B
        have hAB' : Disjoint A B' := hAB.mono_right hB'B
        have hpart_B : B_mat.card + B'.card = s := by
          simpa [B_mat, B', hB_card] using
            Finset.card_filter_add_card_filter_not (· ∈ M.verts) (s := B)
        have hBmat_ncard : B_mat.card = M.edgeSet.ncard := by
          rw [← Set.ncard_coe_finset B_mat]
          have hset : (B_mat : Set V) = M.verts ∩ (B : Set V) := by
            ext v; simp [B_mat, and_comm]
          rw [hset, hM_max.isBipartiteMatchingBetween.ncard_verts_inter_left]
        have hX_ncard : X.ncard = Fintype.card V - 2 * s := by
          have hX_eq : X = (((A ∪ B)ᶜ : Finset V) : Set V) := by
            ext v; simp [X]
          rw [hX_eq, Set.ncard_coe_finset, Finset.card_compl,
            Finset.card_union_of_disjoint hAB, hA_card, hB_card]
          omega
        have hBmat_le : B_mat.card ≤ Fintype.card V - 2 * s := by
          rw [hBmat_ncard, ← hX_ncard]
          exact hM_max.isBipartiteMatchingBetween.ncard_edgeSet_le_right
        have hB'_card : 3 * s - Fintype.card V ≤ B'.card := by omega
        have hdeg_B' : ∀ b ∈ B', G₀.degree b ≤ A.card := by
          intro b hb
          obtain ⟨hbB, hbM⟩ := Finset.mem_filter.mp hb
          have hbA : b ∉ A := Finset.disjoint_right.mp hAB hbB
          rw [hA_card]
          by_contra! hgt_deg
          exact hbM (hZ'_M ⟨⟨hbA, hgt_deg⟩, hbB⟩)
        have hcf' : (G₀.genZykovSymm (A : Set V) (B' : Set V)).CliqueFree 3 :=
          hcf₀.genZykovSymm_three (Finset.disjoint_coe.mpr hAB') hA_ind₀
        have hedge_le : G₀.edgeFinset.card ≤
            (G₀.genZykovSymm (A : Set V) (B' : Set V)).edgeFinset.card :=
          card_edgeFinset_le_genZykovSymm hAB' hdeg_B'
        obtain ⟨M_H, hMH_verts, hMH_max⟩ := exists_maxMatching_induce_compl hAB hM_max.symm
        have hpre_B' : Subtype.val ⁻¹' (B' : Set V) = (B_H : Set W) \ M_H.verts := by
          ext x
          simp only [B', B, hMH_verts, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists, Set.mem_sdiff]
          refine ⟨fun ⟨⟨v, hvA, hvB, hvx⟩, hxM⟩ ↦ ⟨?_, hxM⟩,
            fun ⟨hxB, hxM⟩ ↦ ⟨⟨x.1, x.2, hxB, rfl⟩, hxM⟩⟩
          have h_eq : (⟨v, hvA⟩ : W) = x := Subtype.ext hvx
          exact h_eq ▸ hvB
        have hG'_indep :
            ((G₀.genZykovSymm (A : Set V) (B' : Set V)).induce (A : Set V)ᶜ).indepNum = s := by
          rw [induce_compl_genZykovSymm G₀ (A : Set V) (B' : Set V), hpre_B',
            indepNum_isolateSet_sdiff_verts_eq hBH_ind hBH_card hMH_max, hGA_eq]
        have hA_ind' : (G₀.genZykovSymm (A : Set V) (B' : Set V)).IsIndepSet (A : Set V) :=
          hA_ind₀.genZykovSymm_left (Finset.disjoint_coe.mpr hAB')
        have hdeg_A' : ∀ a ∈ A, (G₀.genZykovSymm (A : Set V) (B' : Set V)).degree a ≤ s :=
          fun a ha ↦ (degree_le_indepNum_induce_compl_of_mem hcf' hA_ind' ha).trans_eq hG'_indep
        have hN_B' : ∀ b' ∈ B',
            (G₀.genZykovSymm (A : Set V) (B' : Set V)).neighborFinset b' ⊆ A := by
          intro b' hb'
          rw [neighborFinset_genZykovSymm_of_mem_right hAB' hb']
        have hG'_bound := card_edgeFinset_le_andrasfaiQuad_two
          h3s h2s hcf' hAB' hA_card hB'_card hdeg_A' hN_B'
        exact (Nat.cast_le.mpr hedge_le).trans hG'_bound

/-- Strengthened Andrásfai pentagon inequality: let `s ∈ [n / 3, n / 2]` and let `G` be a
triangle-free graph on `n = Fintype.card V` vertices containing an independent set `A` of size `s`
with `α(G - A) ≤ s`. Set `Z = {v ∈ V \ A : deg(v) > s}` and let `Q ⊆ V \ (A ∪ Z)` satisfy
`|Q| ≥ 3s - n`. If every independent subset `Z' ⊆ Z` is matchable into `V \ (A ∪ Z' ∪ Q)`, then
`e(G) ≤ n^2 - 4ns + 5s^2`. -/
theorem card_edgeFinset_le_pentagon_of_isMatchableInto {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A Q : Finset V}
    (hs_lo : (1 / 3 : ℝ) * Fintype.card V ≤ s)
    (hs_hi : (s : ℝ) ≤ (1 / 2 : ℝ) * Fintype.card V)
    (hcf : G.CliqueFree 3)
    (hA_ind : G.IsIndepSet (A : Set V))
    (hA_card : A.card = s)
    (hGA_indep : (G.induce (A : Set V)ᶜ).indepNum ≤ s)
    (hQ_sub : (Q : Set V) ⊆ ((A : Set V) ∪ {v : V | v ∉ A ∧ s < G.degree v})ᶜ)
    (hQ_card : 3 * s - Fintype.card V ≤ Q.card)
    (hmatch : ∀ Z' : Set V, Z' ⊆ {v : V | v ∉ A ∧ s < G.degree v} →
      G.IsIndepSet Z' → G.IsMatchableInto Z' ((A : Set V) ∪ Z' ∪ (Q : Set V))ᶜ) :
    (G.edgeFinset.card : ℤ) ≤
      (Fintype.card V : ℤ) ^ 2 - 4 * Fintype.card V * s + 5 * (s : ℤ) ^ 2 := by
  have h3s : Fintype.card V ≤ 3 * s :=
    by exact_mod_cast (by push_cast; linarith : (Fintype.card V : ℝ) ≤ (3 * s : ℕ))
  have h2s : 2 * s ≤ Fintype.card V :=
    by exact_mod_cast (by push_cast; linarith : ((2 * s : ℕ) : ℝ) ≤ Fintype.card V)
  rw [← andrasfaiQuad_two]
  exact card_edgeFinset_le_andrasfaiQuad_two_of_isMatchableInto
    h3s h2s hcf hA_ind hA_card hGA_indep hQ_sub hQ_card hmatch

/-- For any triangle-free graph `G` on `n = Fintype.card V` vertices with `s ∈ [n / 3, n / 2]` and
`α(G) = s`, the high-degree set `Z = {v ∈ V \ A : deg(v) > s}` is empty and `Q = Aᶜ` satisfies
`|Q| = n - s ≥ 3s - n`, so `card_edgeFinset_le_pentagon_of_isMatchableInto` directly yields
`e(G) ≤ n^2 - 4ns + 5s^2`. -/
theorem card_edgeFinset_le_pentagon_of_indepNum_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hs_lo : (1 / 3 : ℝ) * Fintype.card V ≤ s)
    (hs_hi : (s : ℝ) ≤ (1 / 2 : ℝ) * Fintype.card V)
    (hcf : G.CliqueFree 3)
    (hind : G.indepNum = s) :
    (G.edgeFinset.card : ℤ) ≤
      (Fintype.card V : ℤ) ^ 2 - 4 * Fintype.card V * s + 5 * (s : ℤ) ^ 2 := by
  classical
  obtain ⟨A, hA_ind, hA_card⟩ := G.exists_isNIndepSet_indepNum
  rw [hind] at hA_card
  have hGA_indep : (G.induce (A : Set V)ᶜ).indepNum ≤ s := by
    obtain ⟨I, hI_ind, hI_card⟩ := (G.induce (A : Set V)ᶜ).exists_isNIndepSet_indepNum
    let I_V : Finset V := I.map (Function.Embedding.subtype _)
    have hIV_ind : G.IsIndepSet (I_V : Set V) := by
      intro u hu v hv hne hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hI_ind hx hy (Subtype.ext_iff.not.mpr hne) hadj
    rw [← hind, ← hI_card, ← Finset.card_map (Function.Embedding.subtype _) (s := I)]
    exact hIV_ind.card_le_indepNum
  have hZ_empty : {v : V | v ∉ A ∧ s < G.degree v} = ∅ := by
    ext v
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun _ ↦ hind ▸ hcf.degree_le_indepNum v
  have h2s : 2 * s ≤ Fintype.card V :=
    by exact_mod_cast (by push_cast; linarith : ((2 * s : ℕ) : ℝ) ≤ Fintype.card V)
  have hQ_sub : ((Aᶜ : Finset V) : Set V) ⊆
      ((A : Set V) ∪ {v : V | v ∉ A ∧ s < G.degree v})ᶜ := by
    rw [hZ_empty, Set.union_empty, Finset.coe_compl]
  have hQ_card : 3 * s - Fintype.card V ≤ (Aᶜ : Finset V).card := by
    rw [Finset.card_compl, hA_card]; omega
  refine card_edgeFinset_le_pentagon_of_isMatchableInto
    hs_lo hs_hi hcf hA_ind hA_card hGA_indep hQ_sub hQ_card ?_
  intro Z' hZ' _
  rw [hZ_empty, Set.subset_empty_iff] at hZ'
  subst hZ'
  exact G.isMatchableInto_empty_left _

/-! ### 3. Intended-Domain Non-Vacuity and Sharpness Witness on `Fin 7` -/

/-- Concrete intended-domain non-vacuity and sharpness witness for the strengthened Andrásfai
pentagon inequality on `Fin 7` at `s = 3` (`s / n = 3 / 7 ∈ (1 / 3, 1 / 2)`, `3s - n = 2 > 0`):
there exists a triangle-free graph `G` on `Fin 7` whose global independence number satisfies
`α(G) = 4 > s` (so Andrásfai's classical theorem does not apply) and whose high-degree set
`Z = {v ∉ A : deg(v) > 3}` is nonempty, yet `(G, A, Q)` satisfies all hypotheses of
`card_edgeFinset_le_pentagon_of_isMatchableInto` and attains exact equality
`e(G) = 10 = 7^2 - 4 · 7 · 3 + 5 · 3^2`. -/
theorem exists_fin_seven_strengthened_andrasfai_witness :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj) (A Q : Finset (Fin 7)),
      G.CliqueFree 3 ∧
      3 < G.indepNum ∧
      G.IsIndepSet (A : Set (Fin 7)) ∧
      A.card = 3 ∧
      (G.induce (A : Set (Fin 7))ᶜ).indepNum ≤ 3 ∧
      ({v : Fin 7 | v ∉ A ∧ 3 < G.degree v}).Nonempty ∧
      (Q : Set (Fin 7)) ⊆
        ((A : Set (Fin 7)) ∪ {v : Fin 7 | v ∉ A ∧ 3 < G.degree v})ᶜ ∧
      3 * 3 - Fintype.card (Fin 7) ≤ Q.card ∧
      (∀ Z' : Set (Fin 7), Z' ⊆ {v : Fin 7 | v ∉ A ∧ 3 < G.degree v} →
        G.IsIndepSet Z' →
        G.IsMatchableInto Z' ((A : Set (Fin 7)) ∪ Z' ∪ (Q : Set (Fin 7)))ᶜ) ∧
      (G.edgeFinset.card : ℤ) =
        (Fintype.card (Fin 7) : ℤ) ^ 2 - 4 * Fintype.card (Fin 7) * 3 + 5 * (3 : ℤ) ^ 2 := by
  let p (u v : Fin 7) : Bool :=
    ((u == 3 || u == 4 || u == 5) && (v == 0 || v == 1 || v == 2)) || (u == 5 && v == 6)
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun u v ↦ (p u v || p v u) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let A : Finset (Fin 7) := {0, 1, 2}
  let Q : Finset (Fin 7) := {3, 4}
  have hcf : G.CliqueFree 3 := by rw [← cliqueFinset_eq_empty_iff]; decide
  have hind_gt : 3 < G.indepNum := by
    have hind4 : G.IsIndepSet (({0, 1, 2, 6} : Finset (Fin 7)) : Set (Fin 7)) := by decide
    have hcard4 : ({0, 1, 2, 6} : Finset (Fin 7)).card = 4 := by decide
    have hle := hind4.card_le_indepNum
    omega
  have hA_ind : G.IsIndepSet (A : Set (Fin 7)) := by decide
  have hA_card : A.card = 3 := by decide
  have hGA_indep : (G.induce (A : Set (Fin 7))ᶜ).indepNum ≤ 3 := by
    obtain ⟨I, hI_ind, hI_card⟩ := (G.induce (A : Set (Fin 7))ᶜ).exists_isNIndepSet_indepNum
    rw [← hI_card]
    let I_V : Finset (Fin 7) := I.map (Function.Embedding.subtype _)
    have hIV_card : I.card = I_V.card := (Finset.card_map _).symm
    rw [hIV_card]
    have hIV_sub : ∀ x ∈ I_V, x ∈ ({3, 4, 5, 6} : Finset (Fin 7)) := by
      intro x hx
      obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp hx
      change y.1 = x at hyx
      have hxA : x ∉ A := hyx ▸ y.2
      fin_cases x <;> simp_all [A]
    have hnot56 : ¬ ((5 : Fin 7) ∈ I_V ∧ (6 : Fin 7) ∈ I_V) := by
      rintro ⟨h5, h6⟩
      obtain ⟨x5, hx5, hx5_eq⟩ := Finset.mem_map.mp h5
      obtain ⟨x6, hx6, hx6_eq⟩ := Finset.mem_map.mp h6
      change x5.1 = 5 at hx5_eq
      change x6.1 = 6 at hx6_eq
      have hadj_x : (G.induce (A : Set (Fin 7))ᶜ).Adj x5 x6 := by
        change G.Adj x5.1 x6.1
        rw [hx5_eq, hx6_eq]
        decide
      have hne_x : x5 ≠ x6 := fun h ↦ by
        have hv := congrArg Subtype.val h
        rw [hx5_eq, hx6_eq] at hv
        exact absurd hv (by decide)
      exact hI_ind hx5 hx6 hne_x hadj_x
    by_cases h5 : (5 : Fin 7) ∈ I_V
    · have h6 : (6 : Fin 7) ∉ I_V := fun h6 ↦ hnot56 ⟨h5, h6⟩
      have hsub345 : I_V ⊆ ({3, 4, 5} : Finset (Fin 7)) := by
        intro x hx
        have hx4 := hIV_sub x hx
        fin_cases x <;> simp_all
      exact (Finset.card_le_card hsub345).trans (by decide)
    · have hsub346 : I_V ⊆ ({3, 4, 6} : Finset (Fin 7)) := by
        intro x hx
        have hx4 := hIV_sub x hx
        fin_cases x <;> simp_all
      exact (Finset.card_le_card hsub346).trans (by decide)
  have hZ_eq : {v : Fin 7 | v ∉ A ∧ 3 < G.degree v} = {(5 : Fin 7)} := by
    ext v; fin_cases v <;> decide
  have hZ_ne : ({v : Fin 7 | v ∉ A ∧ 3 < G.degree v}).Nonempty := by
    rw [hZ_eq]; exact Set.singleton_nonempty 5
  have hQ_sub :
      (Q : Set (Fin 7)) ⊆ ((A : Set (Fin 7)) ∪ {v : Fin 7 | v ∉ A ∧ 3 < G.degree v})ᶜ := by
    rw [hZ_eq]
    intro x hx
    fin_cases x <;> simp_all [A, Q]
  have hQ_card : 3 * 3 - Fintype.card (Fin 7) ≤ Q.card := by decide
  have hmatch : ∀ Z' : Set (Fin 7), Z' ⊆ {v : Fin 7 | v ∉ A ∧ 3 < G.degree v} →
      G.IsIndepSet Z' →
      G.IsMatchableInto Z' ((A : Set (Fin 7)) ∪ Z' ∪ (Q : Set (Fin 7)))ᶜ := by
    rw [hZ_eq]
    intro Z' hZ' _
    rcases Set.eq_empty_or_nonempty Z' with rfl | ⟨z, hz⟩
    · exact G.isMatchableInto_empty_left _
    · have hZ'_eq : Z' = {(5 : Fin 7)} :=
        Set.Subset.antisymm hZ'
          (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hZ' hz) ▸ hz))
      subst hZ'_eq
      refine (isMatchableInto_iff_exists_injOn).mpr
        ⟨Set.disjoint_singleton_left.mpr (fun h ↦ h (Or.inl (Or.inr (Set.mem_singleton 5)))),
          fun _ ↦ 6, ?_, Set.injOn_singleton _ 5, ?_⟩
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        rintro ((hA6 | h56) | hQ6)
        · exact absurd hA6 (by decide)
        · exact absurd (Set.mem_singleton_iff.mp h56) (by decide)
        · exact absurd hQ6 (by decide)
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        decide
  have hedges : (G.edgeFinset.card : ℤ) =
      (Fintype.card (Fin 7) : ℤ) ^ 2 - 4 * Fintype.card (Fin 7) * 3 + 5 * (3 : ℤ) ^ 2 := by
    have hc : G.edgeFinset.card = 10 := by decide
    rw [hc, Fintype.card_fin]
    norm_num
  exact ⟨G, inferInstance, A, Q, hcf, hind_gt, hA_ind, hA_card, hGA_indep, hZ_ne, hQ_sub,
    hQ_card, hmatch, hedges⟩

end StrengthenedAndrasfai

end Papers.arxiv_2001_11474
