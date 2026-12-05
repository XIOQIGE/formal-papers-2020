module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santana, Jonathan Mousley, David
   Brown, Leroy Beasley, "(2,3) Cordial Trees and Paths", arXiv:2012.10591v1,
   https://arxiv.org/abs/2012.10591v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10591.Preliminaries
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Petersen Graph Non-Orientability and Sharp Maximum Edge Size for $(2,3)$-Orientable Graphs

This module formalizes under standard Lean axioms the applications of the monochromatic-edge
characterization of $(2,3)$-orientability to generalized Petersen graphs, complete graphs, and
extremal edge counts on $n$-vertex graphs:

1. **Generalized Petersen edge counts and non-orientability of the Petersen graph**:
   exact edge cardinality `3 * n` for `SimpleGraph.generalizedPetersenGraph n k` (`3 ≤ n`,
   `1 ≤ k`, `2 * k < n`), specialized to `15` edges on the canonical Petersen graph
   `SimpleGraph.generalizedPetersenGraph 5 2`, parity obstruction to $(2,3)$-orientability on
   `SimpleGraph.generalizedPetersenGraph n k` for every odd `n ≥ 3`, and the resulting
   non-$(2,3)$-orientability of the Petersen graph.
2. **Clique monochromatic counts and maximum-edge formulas**:
   `paperCliqueEdges` ($Z = \binom{\lceil n/2 \rceil}{2} + \binom{\lfloor n/2 \rfloor}{2}$),
   `paperMaxEdgesFormula`, and the sharp maximum edge count `maxOrientableEdges`, together with
   subtraction-safe binomial identities, even-order reduction, congruence comparison modulo `4`,
   and the monochromatic-excess bound $(1/3)\binom{n}{2} < Z$ for $n \ge 6$.
3. **Universal bichromatic and orientable upper bounds, and complete-graph sharpness**:
   exact monochromatic count `paperCliqueEdges (Fintype.card V)` on `⊤ : SimpleGraph V` under any
   friendly vertex labeling, the universal bichromatic bound `bichromaticEdgeBound`, upper bounds
   `edgeSet_ncard_le_maxOrientableEdges` and `arcCount_le_maxOrientableEdges`, non-orientability
   of $K_n$ for $n \ge 6$ (`not_isTwoThreeOrientable_top`), and $(2,3)$-orientability of $K_5$
   (`isTwoThreeOrientable_top_fin5`).
4. **Connected attainment, `IsGreatest` characterizations, and `n % 4 ≠ 2` counterexamples**:
   explicit construction of connected $(2,3)$-orientable simple graphs on `Fin n` attaining
   `maxOrientableEdges n` for all $n \ge 5$, sharp `IsGreatest` theorems on connected simple
   graphs, general simple graphs, and oriented $(2,3)$-cordial digraphs for $n \ge 6$, exact
   agreement with `paperMaxEdgesFormula` when `n % 4 = 2`, and connected counterexamples achieving
   `paperMaxEdgesFormula n + 1` edges whenever $n \ge 6$ and `n % 4 ≠ 2` (with explicit $n = 7$
   evaluations `18` vs `19`).

## Main declarations

- `Papers.arxiv_2012_10591.edgeSet_ncard_generalizedPetersenGraph`,
  `Papers.arxiv_2012_10591.edgeSet_ncard_petersenGraph`,
  `Papers.arxiv_2012_10591.not_isTwoThreeOrientable_generalizedPetersenGraph_of_odd`,
  `Papers.arxiv_2012_10591.not_isTwoThreeOrientable_petersenGraph`
- `Papers.arxiv_2012_10591.paperCliqueEdges`,
  `Papers.arxiv_2012_10591.paperMaxEdgesFormula`,
  `Papers.arxiv_2012_10591.maxOrientableEdges`,
  `Papers.arxiv_2012_10591.paperCliqueEdges_le_choose_two`,
  `Papers.arxiv_2012_10591.choose_sub_paperCliqueEdges`,
  `Papers.arxiv_2012_10591.paperCliqueEdges_of_even`,
  `Papers.arxiv_2012_10591.maxOrientableEdges_eq_paperMaxEdgesFormula_of_mod_four_eq_two`,
  `Papers.arxiv_2012_10591.maxOrientableEdges_eq_paperMaxEdgesFormula_add_one_of_mod_four_ne_two`,
  `Papers.arxiv_2012_10591.maxOrientableEdges_eq_paperMaxEdgesFormula_iff`,
  `Papers.arxiv_2012_10591.one_third_choose_lt_paperCliqueEdges`,
  `Papers.arxiv_2012_10591.maxOrientableEdges_lt_choose_two`
- `Papers.arxiv_2012_10591.monochromaticEdgeCount_top_of_isFriendly`,
  `Papers.arxiv_2012_10591.bichromaticEdgeBound`,
  `Papers.arxiv_2012_10591.edgeSet_ncard_le_maxOrientableEdges`,
  `Papers.arxiv_2012_10591.arcCount_le_maxOrientableEdges`,
  `Papers.arxiv_2012_10591.not_isTwoThreeOrientable_top`,
  `Papers.arxiv_2012_10591.isTwoThreeOrientable_top_fin5`
- `Papers.arxiv_2012_10591.exists_connected_isTwoThreeOrientable_ncard_eq_maxOrientableEdges`,
  `Papers.arxiv_2012_10591.isGreatest_edgeSet_ncard_connected_isTwoThreeOrientable`,
  `Papers.arxiv_2012_10591.isGreatest_edgeSet_ncard_isTwoThreeOrientable`,
  `Papers.arxiv_2012_10591.isGreatest_arcCount_isOriented_isTwoThreeCordialDigraph`,
  `Papers.arxiv_2012_10591.isGreatest_edgeSet_ncard_paperMaxEdgesFormula_of_mod_four_eq_two`,
  `Papers.arxiv_2012_10591.exists_connected_isTwoThreeOrientable_gt_paperMaxEdgesFormula`,
  `Papers.arxiv_2012_10591.paperMaxEdgesFormula_seven`,
  `Papers.arxiv_2012_10591.maxOrientableEdges_seven`,
  `Papers.arxiv_2012_10591.counterexample_paperMaxEdgesFormula_seven`

## Source correspondence

- `ConjectureResolution.tex`:
  - Section 4, Theorem 4.1 (, lines 396–500):
    `edgeSet_ncard_petersenGraph`, `not_isTwoThreeOrientable_petersenGraph`, and odd-order
    generalization `not_isTwoThreeOrientable_generalizedPetersenGraph_of_odd`.
  - Section 4, Theorem 4.2 and Equations (1)–(2) (, lines 501–545):
    `paperCliqueEdges`, `paperMaxEdgesFormula`, `maxOrientableEdges`, `paperCliqueEdges_of_even`,
    `one_third_choose_lt_paperCliqueEdges`, `bichromaticEdgeBound`,
    `edgeSet_ncard_le_maxOrientableEdges`, `arcCount_le_maxOrientableEdges`,
    `not_isTwoThreeOrientable_top`, `isTwoThreeOrientable_top_fin5`, and the `IsGreatest`
    characterizations for $n \ge 6$.

## Formalization Notes

- **Off-by-one discrepancy in Equation (1) when $n \not\equiv 2 \pmod{4}$** (`arXiv:2012.10591v1`,
  Section 4, Theorem 4.2, lines 502–507 and 544):
  Let $B = \binom{n}{2} - Z = \lceil n/2 \rceil \lfloor n/2 \rfloor$ denote the maximum number of
  bichromatic edges under a friendly vertex labeling on $n \ge 6$ vertices. In Equation (1), the
  paper states $|E|_{\max} = B + \lceil B / 2 \rceil$ (`paperMaxEdgesFormula n`). When $B$ is odd
  (equivalently `n % 4 = 2`, such as $n = 6$ in Figure 9 where $B = 9$ and $|E|_{\max} = 14$),
  $\lceil B / 2 \rceil = \lfloor B / 2 \rfloor + 1$ and Equation (1) is exact
  (`isGreatest_edgeSet_ncard_paperMaxEdgesFormula_of_mod_four_eq_two`). When $B = 2k$ is even
  (equivalently `n % 4 ≠ 2`), orienting $k$ cross-edges with label `1` and $k$ cross-edges with
  label `-1` permits $\gamma = k + 1 = \lfloor B / 2 \rfloor + 1$ monochromatic `0`-edges while
  preserving $|k - (k + 1)| \le 1$; for $n \ge 6$, $k + 1 < Z$, so this count of monochromatic
  edges is realizable on a connected simple graph in $\mathcal{G}_n$. Thus the sharp maximum edge
  count for all $n \ge 6$ is $B + \lfloor B / 2 \rfloor + 1$ (`maxOrientableEdges n`), exceeding
  `paperMaxEdgesFormula n` by `1` whenever `n % 4 ≠ 2`
  (`exists_connected_isTwoThreeOrientable_gt_paperMaxEdgesFormula`, concrete $n = 7$ witness
  `counterexample_paperMaxEdgesFormula_seven` with $19 > 18$ edges).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2012_10591

/-! ### 1. Generalized Petersen Edge Counts and Non-Orientability of the Petersen Graph -/

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- For `3 ≤ n`, `1 ≤ k`, and `2 * k < n`, the generalized Petersen graph
`SimpleGraph.generalizedPetersenGraph n k` has `3 * n` undirected edges. -/
theorem edgeSet_ncard_generalizedPetersenGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hnk : 2 * k < n) :
    (SimpleGraph.generalizedPetersenGraph n k).edgeSet.ncard = 3 * n := by
  have hne : NeZero n := ⟨by omega⟩
  let G := SimpleGraph.generalizedPetersenGraph n k
  have hreg : G.IsRegularOfDegree 3 :=
    SimpleGraph.isRegularOfDegree_generalizedPetersenGraph hn hk hnk
  have hcardV : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by
    rw [← Nat.card_eq_fintype_card]
    exact SimpleGraph.card_generalizedPetersenVertex (by omega)
  have hsum : ∑ v : ZMod n ⊕ ZMod n, G.degree v = 6 * n := by
    calc
      ∑ v : ZMod n ⊕ ZMod n, G.degree v = ∑ _v : ZMod n ⊕ ZMod n, 3 :=
        Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = Fintype.card (ZMod n ⊕ ZMod n) * 3 := by simp
      _ = 6 * n := by omega
  have hdeg := G.sum_degrees_eq_twice_card_edges
  rw [hsum] at hdeg
  change G.edgeSet.ncard = 3 * n
  rw [ncard_edgeSet_eq_card_edgeFinset G]
  omega

/-- The Petersen graph `SimpleGraph.generalizedPetersenGraph 5 2` has `15` edges. -/
theorem edgeSet_ncard_petersenGraph :
    (SimpleGraph.generalizedPetersenGraph 5 2).edgeSet.ncard = 15 :=
  edgeSet_ncard_generalizedPetersenGraph (by decide) (by decide) (by decide)

/-- Every generalized Petersen graph `SimpleGraph.generalizedPetersenGraph n k` with `3 ≤ n`,
`1 ≤ k`, `2 * k < n`, and `Odd n` fails to be $(2,3)$-orientable: any friendly labeling assigns
label `1` to an odd number `n` of vertices on a `3`-regular graph with an odd number `3 * n` of
edges, forcing an even monochromatic edge count that cannot equal the odd target `n`. -/
theorem not_isTwoThreeOrientable_generalizedPetersenGraph_of_odd {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) (hodd : Odd n) :
    ¬ IsTwoThreeOrientable (SimpleGraph.generalizedPetersenGraph n k) := by
  have hne : NeZero n := ⟨by omega⟩
  let G := SimpleGraph.generalizedPetersenGraph n k
  intro horient
  obtain ⟨f, hf, hmono⟩ := (isTwoThreeOrientable_iff G).mp horient
  have hedge : G.edgeSet.ncard = 3 * n := edgeSet_ncard_generalizedPetersenGraph hn hk hnk
  rw [hedge, natCeil_div_three, natFloor_div_three] at hmono
  have hmono_eq : monochromaticEdgeCount G f = n := by
    rcases hmono with h | h <;> omega
  have hcardV : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by
    rw [← Nat.card_eq_fintype_card]
    exact SimpleGraph.card_generalizedPetersenVertex (by omega)
  have hones_odd : Odd (f ⁻¹' {1}).ncard := by
    rw [(hf.ncard_preimage_eq_of_even hcardV).2]
    exact hodd
  have hdeg_odd : ∀ v : ZMod n ⊕ ZMod n, Odd (G.neighborSet v).ncard := fun v ↦ by
    rw [SimpleGraph.ncard_neighborSet_generalizedPetersenGraph hn hk hnk v]
    exact ⟨1, rfl⟩
  have hedges_odd : Odd G.edgeSet.ncard := by
    rw [hedge]
    rcases hodd with ⟨m, rfl⟩
    exact ⟨3 * m + 1, by ring⟩
  have heven : Even (monochromaticEdgeCount G f) :=
    even_monochromaticEdgeCount_of_forall_odd_degree G f hdeg_odd hones_odd hedges_odd
  rw [hmono_eq] at heven
  rcases hodd with ⟨m, rfl⟩
  rcases heven with ⟨r, hr⟩
  omega

/-- The Petersen graph `SimpleGraph.generalizedPetersenGraph 5 2` is not $(2,3)$-orientable. -/
theorem not_isTwoThreeOrientable_petersenGraph :
    ¬ IsTwoThreeOrientable (SimpleGraph.generalizedPetersenGraph 5 2) :=
  not_isTwoThreeOrientable_generalizedPetersenGraph_of_odd (by decide) (by decide) (by decide)
    ⟨2, rfl⟩

/-! ### 2. Clique Monochromatic Counts and Maximum-Edge Formulas -/

/-- Sum of monochromatic clique edge counts
$\binom{\lceil n/2 \rceil}{2} + \binom{\lfloor n/2 \rfloor}{2}$ induced by a friendly binary
partition of `n` vertices. -/
noncomputable def paperCliqueEdges (n : ℕ) : ℕ :=
  Nat.choose ⌈(n : ℝ) / 2⌉₊ 2 + Nat.choose ⌊(n : ℝ) / 2⌋₊ 2

/-- Definitional unfolding of `paperCliqueEdges`. -/
lemma paperCliqueEdges_def (n : ℕ) :
    paperCliqueEdges n = Nat.choose ⌈(n : ℝ) / 2⌉₊ 2 + Nat.choose ⌊(n : ℝ) / 2⌋₊ 2 := rfl

/-- The formula $\binom{n}{2} - Z + \lceil (\binom{n}{2} - Z) / 2 \rceil$ with
$Z = \mathrm{paperCliqueEdges}(n)$. -/
noncomputable def paperMaxEdgesFormula (n : ℕ) : ℕ :=
  Nat.choose n 2 - paperCliqueEdges n +
    ⌈((Nat.choose n 2 - paperCliqueEdges n : ℕ) : ℝ) / 2⌉₊

/-- Definitional unfolding of `paperMaxEdgesFormula`. -/
lemma paperMaxEdgesFormula_def (n : ℕ) :
    paperMaxEdgesFormula n =
      Nat.choose n 2 - paperCliqueEdges n +
        ⌈((Nat.choose n 2 - paperCliqueEdges n : ℕ) : ℝ) / 2⌉₊ := rfl

/-- Sharp maximum edge count $\binom{n}{2} - Z + \lfloor (\binom{n}{2} - Z) / 2 \rfloor + 1$ for
$(2,3)$-orientable simple graphs on `n ≥ 6` vertices, where $Z = \mathrm{paperCliqueEdges}(n)$. -/
noncomputable def maxOrientableEdges (n : ℕ) : ℕ :=
  Nat.choose n 2 - paperCliqueEdges n +
    ⌊((Nat.choose n 2 - paperCliqueEdges n : ℕ) : ℝ) / 2⌋₊ + 1

/-- Definitional unfolding of `maxOrientableEdges`. -/
lemma maxOrientableEdges_def (n : ℕ) :
    maxOrientableEdges n =
      Nat.choose n 2 - paperCliqueEdges n +
        ⌊((Nat.choose n 2 - paperCliqueEdges n : ℕ) : ℝ) / 2⌋₊ + 1 := rfl

private lemma two_mul_choose_two_add (m : ℕ) : 2 * Nat.choose m 2 + m = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

private lemma choose_two_eq_paperCliqueEdges_add_mul (n : ℕ) :
    Nat.choose n 2 = paperCliqueEdges n + ⌈(n : ℝ) / 2⌉₊ * ⌊(n : ℝ) / 2⌋₊ := by
  rw [paperCliqueEdges_def]
  set a := ⌈(n : ℝ) / 2⌉₊
  set b := ⌊(n : ℝ) / 2⌋₊
  have hab : a + b = n := by
    dsimp [a, b]
    rw [natCeil_div_two, natFloor_div_two]
    omega
  have hn2 := two_mul_choose_two_add n
  have ha2 := two_mul_choose_two_add a
  have hb2 := two_mul_choose_two_add b
  have hsq : n * n = a * a + b * b + 2 * (a * b) := by
    rw [← hab]
    ring
  omega

/-- For every `n : ℕ`, `paperCliqueEdges n` does not exceed `Nat.choose n 2`. -/
theorem paperCliqueEdges_le_choose_two (n : ℕ) :
    paperCliqueEdges n ≤ Nat.choose n 2 := by
  have h := choose_two_eq_paperCliqueEdges_add_mul n
  omega

/-- Subtracting `paperCliqueEdges n` from `Nat.choose n 2` yields the complete bipartite edge count
`⌈(n : ℝ) / 2⌉₊ * ⌊(n : ℝ) / 2⌋₊`. -/
theorem choose_sub_paperCliqueEdges (n : ℕ) :
    Nat.choose n 2 - paperCliqueEdges n = ⌈(n : ℝ) / 2⌉₊ * ⌊(n : ℝ) / 2⌋₊ := by
  have h := choose_two_eq_paperCliqueEdges_add_mul n
  omega

/-- Computable natural-division formula for `paperCliqueEdges`:
`paperCliqueEdges n = (n / 2) * ((n - 1) / 2)`. -/
theorem paperCliqueEdges_eq_div_mul (n : ℕ) :
    paperCliqueEdges n = (n / 2) * ((n - 1) / 2) := by
  rw [paperCliqueEdges_def, natCeil_div_two, natFloor_div_two]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | m
    · simp
    · have hc1 : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
      have hc2 : 2 * (m + 1) / 2 = m + 1 := by omega
      have hc3 : (2 * (m + 1) - 1) / 2 = m := by omega
      rw [hc1, hc2, hc3]
      have hm := two_mul_choose_two_add (m + 1)
      have hprod : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  · have hc1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hc2 : (2 * k + 1) / 2 = k := by omega
    have hc3 : (2 * k + 1 - 1) / 2 = k := by omega
    have hsucc : Nat.choose (k + 1) 2 = k + Nat.choose k 2 := by
      simpa using Nat.choose_succ_succ k 1
    rw [hc1, hc2, hc3, hsucc]
    have hk := two_mul_choose_two_add k
    omega

/-- When `n` is even, `paperCliqueEdges n = 2 * Nat.choose (n / 2) 2`. -/
theorem paperCliqueEdges_of_even {n : ℕ} (hn : Even n) :
    paperCliqueEdges n = 2 * Nat.choose (n / 2) 2 := by
  rw [paperCliqueEdges_def, natCeil_div_two, natFloor_div_two]
  rcases hn with ⟨k, rfl⟩
  have h1 : (k + k + 1) / 2 = k := by omega
  have h2 : (k + k) / 2 = k := by omega
  rw [h1, h2]
  omega

@[simp]
theorem paperCliqueEdges_zero : paperCliqueEdges 0 = 0 := by
  rw [paperCliqueEdges_eq_div_mul]

@[simp]
theorem paperCliqueEdges_one : paperCliqueEdges 1 = 0 := by
  rw [paperCliqueEdges_eq_div_mul]

/-- Computable natural-division formula for `paperMaxEdgesFormula`. -/
theorem paperMaxEdgesFormula_eq (n : ℕ) :
    paperMaxEdgesFormula n =
      ((n + 1) / 2) * (n / 2) + (((n + 1) / 2) * (n / 2) + 1) / 2 := by
  rw [paperMaxEdgesFormula_def, choose_sub_paperCliqueEdges, natCeil_div_two, natCeil_div_two,
    natFloor_div_two]

/-- Computable natural-division formula for `maxOrientableEdges`. -/
theorem maxOrientableEdges_eq (n : ℕ) :
    maxOrientableEdges n =
      ((n + 1) / 2) * (n / 2) + ((n + 1) / 2) * (n / 2) / 2 + 1 := by
  rw [maxOrientableEdges_def, choose_sub_paperCliqueEdges, natFloor_div_two, natCeil_div_two,
    natFloor_div_two]

private lemma odd_bipartiteCount_iff_mod_four_eq_two (n : ℕ) :
    ((n + 1) / 2) * (n / 2) % 2 = 1 ↔ n % 4 = 2 := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  set q := n / 4
  have hn : n = 4 * q + n % 4 := (Nat.div_add_mod n 4).symm
  rcases hmod with h0 | h1 | h2 | h3
  · have h1' : (n + 1) / 2 = 2 * q := by omega
    have h2' : n / 2 = 2 * q := by omega
    rw [h1', h2']
    have hev : 2 * q * (2 * q) = 2 * (2 * q * q) := by ring
    omega
  · have h1' : (n + 1) / 2 = 2 * q + 1 := by omega
    have h2' : n / 2 = 2 * q := by omega
    rw [h1', h2']
    have hev : (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) := by ring
    omega
  · have h1' : (n + 1) / 2 = 2 * q + 1 := by omega
    have h2' : n / 2 = 2 * q + 1 := by omega
    rw [h1', h2']
    have hod : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
    omega
  · have h1' : (n + 1) / 2 = 2 * q + 2 := by omega
    have h2' : n / 2 = 2 * q + 1 := by omega
    rw [h1', h2']
    have hev : (2 * q + 2) * (2 * q + 1) = 2 * ((q + 1) * (2 * q + 1)) := by ring
    omega

/-- When `n % 4 = 2`, the bipartite edge count `Nat.choose n 2 - paperCliqueEdges n` is odd and
`maxOrientableEdges n` agrees with `paperMaxEdgesFormula n`. -/
theorem maxOrientableEdges_eq_paperMaxEdgesFormula_of_mod_four_eq_two {n : ℕ}
    (hmod : n % 4 = 2) :
    maxOrientableEdges n = paperMaxEdgesFormula n := by
  have hodd := (odd_bipartiteCount_iff_mod_four_eq_two n).mpr hmod
  rw [maxOrientableEdges_eq, paperMaxEdgesFormula_eq]
  omega

/-- When `n % 4 ≠ 2`, the bipartite edge count `Nat.choose n 2 - paperCliqueEdges n` is even and
`maxOrientableEdges n = paperMaxEdgesFormula n + 1`. -/
theorem maxOrientableEdges_eq_paperMaxEdgesFormula_add_one_of_mod_four_ne_two {n : ℕ}
    (hmod : n % 4 ≠ 2) :
    maxOrientableEdges n = paperMaxEdgesFormula n + 1 := by
  have hnot_odd : ((n + 1) / 2) * (n / 2) % 2 ≠ 1 :=
    mt (odd_bipartiteCount_iff_mod_four_eq_two n).mp hmod
  rw [maxOrientableEdges_eq, paperMaxEdgesFormula_eq]
  omega

/-- Exact congruence criterion: `maxOrientableEdges n = paperMaxEdgesFormula n` holds if and only
if `n % 4 = 2`. -/
theorem maxOrientableEdges_eq_paperMaxEdgesFormula_iff {n : ℕ} :
    maxOrientableEdges n = paperMaxEdgesFormula n ↔ n % 4 = 2 := by
  by_cases hmod : n % 4 = 2
  · exact ⟨fun _ ↦ hmod, fun _ ↦ maxOrientableEdges_eq_paperMaxEdgesFormula_of_mod_four_eq_two hmod⟩
  · rw [maxOrientableEdges_eq_paperMaxEdgesFormula_add_one_of_mod_four_ne_two hmod]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h hmod⟩

private lemma choose_two_lt_three_mul_paperCliqueEdges {n : ℕ} (hn : 5 ≤ n) :
    Nat.choose n 2 < 3 * paperCliqueEdges n := by
  rw [choose_two_eq_paperCliqueEdges_add_mul, natCeil_div_two, natFloor_div_two,
    paperCliqueEdges_eq_div_mul]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    have h1 : (2 * (d + 3) + 1) / 2 = d + 3 := by omega
    have h2 : 2 * (d + 3) / 2 = d + 3 := by omega
    have h3 : (2 * (d + 3) - 1) / 2 = d + 2 := by omega
    rw [h1, h2, h3]
    nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
    have h1 : (2 * (d + 2) + 1 + 1) / 2 = d + 3 := by omega
    have h2 : (2 * (d + 2) + 1) / 2 = d + 2 := by omega
    have h3 : (2 * (d + 2) + 1 - 1) / 2 = d + 2 := by omega
    rw [h1, h2, h3]
    nlinarith

/-- For every `n ≥ 6`, the monochromatic clique edge count `paperCliqueEdges n` strictly exceeds
one third of the complete-graph edge count `Nat.choose n 2`. -/
theorem one_third_choose_lt_paperCliqueEdges {n : ℕ} (hn : 6 ≤ n) :
    (1 / 3 : ℝ) * (Nat.choose n 2 : ℝ) < (paperCliqueEdges n : ℝ) := by
  have hnat : Nat.choose n 2 < 3 * paperCliqueEdges n :=
    choose_two_lt_three_mul_paperCliqueEdges (by omega)
  have hreal : (Nat.choose n 2 : ℝ) < 3 * (paperCliqueEdges n : ℝ) := by exact_mod_cast hnat
  linarith

private lemma floor_half_sub_add_one_le_paperCliqueEdges {n : ℕ} (hn : 5 ≤ n) :
    ⌊((Nat.choose n 2 - paperCliqueEdges n : ℕ) : ℝ) / 2⌋₊ + 1 ≤ paperCliqueEdges n := by
  have hlt := choose_two_lt_three_mul_paperCliqueEdges hn
  have hle := paperCliqueEdges_le_choose_two n
  rw [natFloor_div_two]
  omega

private lemma floor_half_sub_add_one_lt_paperCliqueEdges {n : ℕ} (hn : 6 ≤ n) :
    ⌊((Nat.choose n 2 - paperCliqueEdges n : ℕ) : ℝ) / 2⌋₊ + 1 < paperCliqueEdges n := by
  rw [natFloor_div_two, choose_sub_paperCliqueEdges, natCeil_div_two, natFloor_div_two,
    paperCliqueEdges_eq_div_mul]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    have h1 : (2 * (d + 3) + 1) / 2 = d + 3 := by omega
    have h2 : 2 * (d + 3) / 2 = d + 3 := by omega
    have h3 : (2 * (d + 3) - 1) / 2 = d + 2 := by omega
    rw [h1, h2, h3]
    set x := (d + 3) * (d + 3)
    set y := (d + 3) * (d + 2)
    have hxy : x + 3 ≤ 2 * y := by dsimp [x, y]; nlinarith
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    have h1 : (2 * (d + 3) + 1 + 1) / 2 = d + 4 := by omega
    have h2 : (2 * (d + 3) + 1) / 2 = d + 3 := by omega
    have h3 : (2 * (d + 3) + 1 - 1) / 2 = d + 3 := by omega
    rw [h1, h2, h3]
    set x := (d + 4) * (d + 3)
    set y := (d + 3) * (d + 3)
    have hxy : x + 3 ≤ 2 * y := by dsimp [x, y]; nlinarith
    omega

/-- For every `n ≥ 6`, `maxOrientableEdges n` is strictly less than the complete-graph edge count
`Nat.choose n 2`. -/
theorem maxOrientableEdges_lt_choose_two {n : ℕ} (hn : 6 ≤ n) :
    maxOrientableEdges n < Nat.choose n 2 := by
  have hlt := floor_half_sub_add_one_lt_paperCliqueEdges hn
  have hle := paperCliqueEdges_le_choose_two n
  rw [maxOrientableEdges_def]
  omega

/-! ### 3. Universal Upper Bounds and Complete-Graph Corollaries -/

private lemma card_filter_mono_add_bichrom {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → Fin 2) [DecidablePred (IsMonochromaticEdge f)] :
    monochromaticEdgeCount G f +
      #(G.edgeFinset.filter fun e ↦ ¬ IsMonochromaticEdge f e) = G.edgeSet.ncard := by
  classical
  rw [monochromaticEdgeCount_eq_card_filter G f, ncard_edgeSet_eq_card_edgeFinset G]
  have hdisj : Disjoint (G.edgeFinset.filter (IsMonochromaticEdge f))
      (G.edgeFinset.filter fun e ↦ ¬ IsMonochromaticEdge f e) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private lemma card_bichrom_top_of_isFriendly {V : Type*} [Fintype V] [DecidableEq V]
    {f : V → Fin 2} (hf : IsFriendly f) [DecidablePred (IsMonochromaticEdge f)] :
    #((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ ¬ IsMonochromaticEdge f e) =
      Nat.choose (Fintype.card V) 2 - paperCliqueEdges (Fintype.card V) := by
  let S₀ : Finset V := Finset.univ.filter fun v ↦ f v = 0
  let S₁ : Finset V := Finset.univ.filter fun v ↦ f v = 1
  have hbij : #(S₀ ×ˢ S₁) =
      #((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ ¬ IsMonochromaticEdge f e) := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
      have hu0 : f p.1 = 0 := (Finset.mem_filter.mp hu).2
      have hv1 : f p.2 = 1 := (Finset.mem_filter.mp hv).2
      have hne_f : f p.1 ≠ f p.2 := by rw [hu0, hv1]; decide
      have hne_v : p.1 ≠ p.2 := fun h ↦ hne_f (congrArg f h)
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet ⊤).mpr hne_v)
      · rwa [isMonochromaticEdge_mk]
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨_, hv₂⟩ := Finset.mem_product.mp hp₂
      have hu₁0 : f p₁.1 = 0 := (Finset.mem_filter.mp hu₁).2
      have hv₂1 : f p₂.2 = 1 := (Finset.mem_filter.mp hv₂).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exfalso
        have h01 : (0 : Fin 2) = 1 := hu₁0.symm.trans ((congrArg f h1).trans hv₂1)
        exact Fin.zero_ne_one h01
    · intro e he
      obtain ⟨he_top, hnot_mono⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
        rw [isMonochromaticEdge_mk] at hnot_mono
        have hcases : (f u = 0 ∧ f v = 1) ∨ (f u = 1 ∧ f v = 0) := by
          generalize f u = a at hnot_mono ⊢
          generalize f v = b at hnot_mono ⊢
          fin_cases a <;> fin_cases b <;> simp_all
        rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
        · exact ⟨(u, v), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1⟩⟩, Sym2.eq_swap⟩
  have hS0 : #S₀ = (f ⁻¹' {0}).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [S₀]
  have hS1 : #S₁ = (f ⁻¹' {1}).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [S₁]
  rw [← hbij, Finset.card_product, hS0, hS1, choose_sub_paperCliqueEdges]
  rcases hf.ncard_preimage_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1, mul_comm]

/-- Under any friendly vertex labeling `f : V → Fin 2` of a finite vertex type `V`, the complete
graph `⊤ : SimpleGraph V` has `paperCliqueEdges (Fintype.card V)` monochromatic edges. -/
theorem monochromaticEdgeCount_top_of_isFriendly {V : Type*} [Fintype V] {f : V → Fin 2}
    (hf : IsFriendly f) :
    monochromaticEdgeCount (⊤ : SimpleGraph V) f = paperCliqueEdges (Fintype.card V) := by
  classical
  have hpart := card_filter_mono_add_bichrom (⊤ : SimpleGraph V) f
  have hbichrom := card_bichrom_top_of_isFriendly hf
  have htop_edges : (⊤ : SimpleGraph V).edgeSet.ncard = Nat.choose (Fintype.card V) 2 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hle := paperCliqueEdges_le_choose_two (Fintype.card V)
  omega

/-- For any finite simple graph `G : SimpleGraph V` and friendly vertex labeling `f : V → Fin 2`,
the number of bichromatic edges `G.edgeSet.ncard - monochromaticEdgeCount G f` is at most
`Nat.choose (Fintype.card V) 2 - paperCliqueEdges (Fintype.card V)`. -/
theorem bichromaticEdgeBound {V : Type*} [Fintype V] (G : SimpleGraph V) {f : V → Fin 2}
    (hf : IsFriendly f) :
    G.edgeSet.ncard - monochromaticEdgeCount G f ≤
      Nat.choose (Fintype.card V) 2 - paperCliqueEdges (Fintype.card V) := by
  classical
  have hpart := card_filter_mono_add_bichrom G f
  have hsub : G.edgeFinset.filter (fun e ↦ ¬ IsMonochromaticEdge f e) ⊆
      (⊤ : SimpleGraph V).edgeFinset.filter (fun e ↦ ¬ IsMonochromaticEdge f e) :=
    Finset.filter_subset_filter _ (SimpleGraph.edgeFinset_mono le_top)
  have hle_bichrom := Finset.card_le_card hsub
  rw [card_bichrom_top_of_isFriendly hf] at hle_bichrom
  omega

/-- Every $(2,3)$-orientable finite simple graph `G : SimpleGraph V` has at most
`maxOrientableEdges (Fintype.card V)` edges. -/
theorem edgeSet_ncard_le_maxOrientableEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : IsTwoThreeOrientable G) :
    G.edgeSet.ncard ≤ maxOrientableEdges (Fintype.card V) := by
  obtain ⟨D, hD, hcord⟩ := isTwoThreeOrientable_iff_exists_orientation.mp hG
  obtain ⟨f, hf_cord⟩ := isTwoThreeCordialDigraph_iff.mp hcord
  obtain ⟨hf, _, h10, h20⟩ := isTwoThreeCordialLabeling_iff_counts.mp hf_cord
  have harc0 := arcZeroCount_eq_monochromaticEdgeCount hD f
  have harc12 := arcOneCount_add_arcNegOneCount_eq_sub hD f
  have hmono_le := monochromaticEdgeCount_le_ncard_edgeSet G f
  have hbichrom := bichromaticEdgeBound G hf
  rw [harc0, abs_le] at h10 h20
  rw [maxOrientableEdges_def, natFloor_div_two]
  omega

/-- Every oriented $(2,3)$-cordial finite digraph `D : Digraph V` has at most
`maxOrientableEdges (Fintype.card V)` directed arcs. -/
theorem arcCount_le_maxOrientableEdges {V : Type*} [Fintype V] (D : Digraph V)
    (hD : D.IsOriented) (hc : IsTwoThreeCordialDigraph D) :
    D.arcCount ≤ maxOrientableEdges (Fintype.card V) := by
  classical
  have hor : D.IsOrientationOf D.toSimpleGraphInclusive :=
    Digraph.isOrientationOf_iff.mpr ⟨hD, rfl⟩
  have hG : IsTwoThreeOrientable D.toSimpleGraphInclusive :=
    isTwoThreeOrientable_iff_exists_orientation.mpr ⟨D, hor, hc⟩
  have harc : D.arcCount = D.toSimpleGraphInclusive.edgeSet.ncard := by
    rw [hor.arcCount_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
  rw [harc]
  exact edgeSet_ncard_le_maxOrientableEdges D.toSimpleGraphInclusive hG

/-- For every finite vertex type `V` with `6 ≤ Fintype.card V`, the complete graph
`⊤ : SimpleGraph V` is not $(2,3)$-orientable. -/
theorem not_isTwoThreeOrientable_top {V : Type*} [Fintype V] (hn : 6 ≤ Fintype.card V) :
    ¬ IsTwoThreeOrientable (⊤ : SimpleGraph V) := by
  intro htop
  have hle := edgeSet_ncard_le_maxOrientableEdges (⊤ : SimpleGraph V) htop
  have hlt := maxOrientableEdges_lt_choose_two hn
  have hcard : (⊤ : SimpleGraph V).edgeSet.ncard = Nat.choose (Fintype.card V) 2 := by
    classical
    rw [ncard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  omega

/-- Sharpness of `6 ≤ Fintype.card V` for complete graphs: the five-vertex complete graph
`⊤ : SimpleGraph (Fin 5)` is $(2,3)$-orientable (attaining `10 = maxOrientableEdges 5` edges). -/
theorem isTwoThreeOrientable_top_fin5 :
    IsTwoThreeOrientable (⊤ : SimpleGraph (Fin 5)) := by
  obtain ⟨f, hf⟩ := exists_isFriendly (V := Fin 5) (by decide)
  rw [isTwoThreeOrientable_iff]
  refine ⟨f, hf, .inl ?_⟩
  rw [monochromaticEdgeCount_top_of_isFriendly hf, Fintype.card_fin]
  have hcard : (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide
  rw [hcard, natCeil_div_three, paperCliqueEdges_eq_div_mul]

/-! ### 4. Connected Attainment, `IsGreatest` Characterizations, and Discrepancy Witnesses -/

private def halfThresholdLabeling (n : ℕ) (i : Fin n) : Fin 2 :=
  if i.val < (n + 1) / 2 then 0 else 1

private lemma isFriendly_halfThresholdLabeling {n : ℕ} (hn : 2 ≤ n) :
    IsFriendly (halfThresholdLabeling n) := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [isFriendly_iff_abs_sub_le_one hcard]
  have hk_le : (n + 1) / 2 ≤ n := by omega
  have h0_eq : (halfThresholdLabeling n ⁻¹' {0}).ncard = (n + 1) / 2 := by
    have hset : halfThresholdLabeling n ⁻¹' {0} =
        ((Finset.univ.image (Fin.castLE hk_le) : Finset (Fin n)) : Set (Fin n)) := by
      ext i
      simp only [Set.mem_preimage, Set.mem_singleton_iff, halfThresholdLabeling, Finset.mem_coe,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hi
        split_ifs at hi with hlt
        · exact ⟨⟨i.val, hlt⟩, rfl⟩
        · exact absurd hi Fin.zero_ne_one.symm
      · rintro ⟨j, rfl⟩
        simp
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (Fin.castLE_injective hk_le),
      Finset.card_fin]
  have hsum := ncard_preimage_zero_add_ncard_preimage_one (halfThresholdLabeling n)
  rw [Fintype.card_fin] at hsum
  rw [abs_le]
  omega

private theorem exists_connected_isTwoThreeOrientable_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ IsTwoThreeOrientable G ∧ G.edgeSet.ncard = maxOrientableEdges n := by
  classical
  let f := halfThresholdLabeling n
  have hf : IsFriendly f := isFriendly_halfThresholdLabeling (by omega)
  let monoTop : Finset (Sym2 (Fin n)) :=
    (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (IsMonochromaticEdge f)
  let bichromTop : Finset (Sym2 (Fin n)) :=
    (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ ¬ IsMonochromaticEdge f e
  have hmonoTop_card : #monoTop = paperCliqueEdges n := by
    have h := monochromaticEdgeCount_top_of_isFriendly hf
    rw [monochromaticEdgeCount_eq_card_filter (⊤ : SimpleGraph (Fin n)) f, Fintype.card_fin] at h
    exact h
  have hbichromTop_card : #bichromTop = Nat.choose n 2 - paperCliqueEdges n := by
    simpa [bichromTop, Fintype.card_fin] using card_bichrom_top_of_isFriendly hf
  let m₀ : ℕ := ⌊((Nat.choose n 2 - paperCliqueEdges n : ℕ) : ℝ) / 2⌋₊ + 1
  have hm₀_le : m₀ ≤ #monoTop := by
    rw [hmonoTop_card]
    exact floor_half_sub_add_one_le_paperCliqueEdges hn
  obtain ⟨M, hM_sub, hM_card⟩ := Finset.exists_subset_card_eq hm₀_le
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧ (f u ≠ f v ∨ s(u, v) ∈ M)
      symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp Ne.symm fun hM ↦ by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hconn : G.Connected := by
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨n - 1, by omega⟩
    have hfv₀ : f v₀ = 0 := by
      have hlt : (0 : ℕ) < (n + 1) / 2 := by omega
      simp [f, halfThresholdLabeling, v₀, hlt]
    have hfv₁ : f v₁ = 1 := by
      have hnlt : ¬ (n - 1 < (n + 1) / 2) := by omega
      simp [f, halfThresholdLabeling, v₁, hnlt]
    have hadj₀₁ : G.Adj v₀ v₁ := by
      have hne_f : f v₀ ≠ f v₁ := by rw [hfv₀, hfv₁]; decide
      exact ⟨fun h ↦ hne_f (congrArg f h), .inl hne_f⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨v₀, fun u ↦ ?_⟩
    by_cases hfu : f u = 0
    · have hne_f : f v₁ ≠ f u := by rw [hfv₁, hfu]; decide
      have hadj₁u : G.Adj v₁ u := ⟨fun h ↦ hne_f (congrArg f h), .inl hne_f⟩
      exact hadj₀₁.reachable.trans hadj₁u.reachable
    · have hfu1 : f u = 1 := by
        generalize f u = a at hfu ⊢
        fin_cases a <;> simp_all
      have hne_f : f v₀ ≠ f u := by rw [hfv₀, hfu1]; decide
      have hadj₀u : G.Adj v₀ u := ⟨fun h ↦ hne_f (congrArg f h), .inl hne_f⟩
      exact hadj₀u.reachable
  have hedgeFinset_eq : G.edgeFinset = bichromTop ∪ M := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        bichromTop, Finset.mem_filter, SimpleGraph.top_adj, isMonochromaticEdge_mk, G]
      refine ⟨fun ⟨hne, h⟩ ↦ h.elim (fun hnf ↦ .inl ⟨hne, hnf⟩) .inr, ?_⟩
      rintro (⟨hne, hnf⟩ | hM)
      · exact ⟨hne, .inl hnf⟩
      · have htop : s(u, v) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
          (Finset.mem_filter.mp (hM_sub hM)).1
        have hne : u ≠ v := (SimpleGraph.mem_edgeSet ⊤).mp (SimpleGraph.mem_edgeFinset.mp htop)
        exact ⟨hne, .inr hM⟩
  have hdisj : Disjoint bichromTop M := by
    refine Finset.disjoint_left.mpr fun e hb hM ↦ ?_
    have hnot := (Finset.mem_filter.mp hb).2
    have his := (Finset.mem_filter.mp (hM_sub hM)).2
    exact hnot his
  have hncard_G : G.edgeSet.ncard = maxOrientableEdges n := by
    rw [ncard_edgeSet_eq_card_edgeFinset G, hedgeFinset_eq, Finset.card_union_of_disjoint hdisj,
      hbichromTop_card, hM_card, maxOrientableEdges_def]
    omega
  have hmono_G : monochromaticEdgeCount G f = m₀ := by
    rw [monochromaticEdgeCount_eq_card_filter G f]
    have hfilter_eq : G.edgeFinset.filter (IsMonochromaticEdge f) = M := by
      ext e
      simp only [hedgeFinset_eq, Finset.mem_filter, Finset.mem_union]
      refine ⟨?_, fun hM ↦ ⟨.inr hM, (Finset.mem_filter.mp (hM_sub hM)).2⟩⟩
      rintro ⟨hb | hM, hmono⟩
      · exact absurd hmono (Finset.mem_filter.mp hb).2
      · exact hM
    rw [hfilter_eq, hM_card]
  have horient : IsTwoThreeOrientable G := by
    rw [isTwoThreeOrientable_iff]
    refine ⟨f, hf, .inl ?_⟩
    rw [hmono_G, hncard_G, maxOrientableEdges_def, natCeil_div_three]
    dsimp [m₀]
    rw [natFloor_div_two]
    omega
  exact ⟨G, hconn, horient, hncard_G⟩

/-- For every `n ≥ 6`, there exists a connected $(2,3)$-orientable simple graph on `Fin n` whose
edge count equals `maxOrientableEdges n`. -/
theorem exists_connected_isTwoThreeOrientable_ncard_eq_maxOrientableEdges {n : ℕ}
    (hn : 6 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ IsTwoThreeOrientable G ∧ G.edgeSet.ncard = maxOrientableEdges n :=
  exists_connected_isTwoThreeOrientable_of_five_le (by omega)

/-- For every `n ≥ 6`, `maxOrientableEdges n` is the greatest edge count attained among all
connected $(2,3)$-orientable simple graphs on `Fin n`. -/
theorem isGreatest_edgeSet_ncard_connected_isTwoThreeOrientable {n : ℕ} (hn : 6 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ G : SimpleGraph (Fin n),
        G.Connected ∧ IsTwoThreeOrientable G ∧ G.edgeSet.ncard = m}
      (maxOrientableEdges n) := by
  refine ⟨exists_connected_isTwoThreeOrientable_ncard_eq_maxOrientableEdges hn, ?_⟩
  rintro m ⟨G, -, hG, rfl⟩
  simpa [Fintype.card_fin] using edgeSet_ncard_le_maxOrientableEdges G hG

/-- For every `n ≥ 6`, `maxOrientableEdges n` is the greatest edge count attained among all
$(2,3)$-orientable simple graphs on `Fin n`. -/
theorem isGreatest_edgeSet_ncard_isTwoThreeOrientable {n : ℕ} (hn : 6 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ G : SimpleGraph (Fin n), IsTwoThreeOrientable G ∧ G.edgeSet.ncard = m}
      (maxOrientableEdges n) := by
  obtain ⟨G₀, -, hG₀, hcard₀⟩ :=
    exists_connected_isTwoThreeOrientable_ncard_eq_maxOrientableEdges hn
  refine ⟨⟨G₀, hG₀, hcard₀⟩, ?_⟩
  rintro m ⟨G, hG, rfl⟩
  simpa [Fintype.card_fin] using edgeSet_ncard_le_maxOrientableEdges G hG

/-- For every `n ≥ 6`, `maxOrientableEdges n` is the greatest arc count attained among all
oriented $(2,3)$-cordial digraphs on `Fin n`. -/
theorem isGreatest_arcCount_isOriented_isTwoThreeCordialDigraph {n : ℕ} (hn : 6 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ D : Digraph (Fin n), D.IsOriented ∧ IsTwoThreeCordialDigraph D ∧ D.arcCount = m}
      (maxOrientableEdges n) := by
  classical
  obtain ⟨G₀, -, hG₀, hcard₀⟩ :=
    exists_connected_isTwoThreeOrientable_ncard_eq_maxOrientableEdges hn
  obtain ⟨D₀, hD₀, hcord₀⟩ := isTwoThreeOrientable_iff_exists_orientation.mp hG₀
  have harc₀ : D₀.arcCount = maxOrientableEdges n := by
    rw [hD₀.arcCount_eq_card_edgeFinset, ← ncard_edgeSet_eq_card_edgeFinset, hcard₀]
  refine ⟨⟨D₀, hD₀.isOriented, hcord₀, harc₀⟩, ?_⟩
  rintro m ⟨D, hD, hcord, rfl⟩
  simpa [Fintype.card_fin] using arcCount_le_maxOrientableEdges D hD hcord

/-- When `6 ≤ n` and `n % 4 = 2`, `paperMaxEdgesFormula n` is the exact greatest edge count
among connected $(2,3)$-orientable simple graphs on `Fin n`. -/
theorem isGreatest_edgeSet_ncard_paperMaxEdgesFormula_of_mod_four_eq_two {n : ℕ} (hn : 6 ≤ n)
    (hmod : n % 4 = 2) :
    IsGreatest
      {m : ℕ | ∃ G : SimpleGraph (Fin n),
        G.Connected ∧ IsTwoThreeOrientable G ∧ G.edgeSet.ncard = m}
      (paperMaxEdgesFormula n) := by
  rw [← maxOrientableEdges_eq_paperMaxEdgesFormula_of_mod_four_eq_two hmod]
  exact isGreatest_edgeSet_ncard_connected_isTwoThreeOrientable hn

/-- Concrete evaluation at `n = 6` (`6 % 4 = 2`): both `paperMaxEdgesFormula 6` and
`maxOrientableEdges 6` equal `14`. -/
theorem paperMaxEdgesFormula_six_eq_maxOrientableEdges_six :
    paperMaxEdgesFormula 6 = 14 ∧ maxOrientableEdges 6 = 14 := by
  rw [paperMaxEdgesFormula_eq, maxOrientableEdges_eq]
  decide

/-- Whenever `6 ≤ n` and `n % 4 ≠ 2`, there exists a connected $(2,3)$-orientable simple graph on
`Fin n` with `paperMaxEdgesFormula n + 1` edges, exceeding `paperMaxEdgesFormula n` by `1`. -/
theorem exists_connected_isTwoThreeOrientable_gt_paperMaxEdgesFormula {n : ℕ} (hn : 6 ≤ n)
    (hmod : n % 4 ≠ 2) :
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ IsTwoThreeOrientable G ∧ G.edgeSet.ncard = paperMaxEdgesFormula n + 1 := by
  rw [← maxOrientableEdges_eq_paperMaxEdgesFormula_add_one_of_mod_four_ne_two hmod]
  exact exists_connected_isTwoThreeOrientable_ncard_eq_maxOrientableEdges hn

/-- At `n = 7`, `paperMaxEdgesFormula 7` evaluates to `18`. -/
theorem paperMaxEdgesFormula_seven : paperMaxEdgesFormula 7 = 18 := by
  rw [paperMaxEdgesFormula_eq]

/-- At `n = 7`, the sharp maximum edge count `maxOrientableEdges 7` evaluates to `19`. -/
theorem maxOrientableEdges_seven : maxOrientableEdges 7 = 19 := by
  rw [maxOrientableEdges_eq]

/-- Concrete seven-vertex counterexample to `paperMaxEdgesFormula`: there exists a connected
$(2,3)$-orientable simple graph on `Fin 7` with `19` edges, strictly exceeding
`paperMaxEdgesFormula 7 = 18`. -/
theorem counterexample_paperMaxEdgesFormula_seven :
    ∃ G : SimpleGraph (Fin 7),
      G.Connected ∧ IsTwoThreeOrientable G ∧ G.edgeSet.ncard = 19 ∧
        paperMaxEdgesFormula 7 < G.edgeSet.ncard := by
  obtain ⟨G, hconn, horient, hcard⟩ :=
    exists_connected_isTwoThreeOrientable_gt_paperMaxEdgesFormula (n := 7) (by decide) (by decide)
  rw [paperMaxEdgesFormula_seven] at hcard
  refine ⟨G, hconn, horient, hcard, ?_⟩
  rw [paperMaxEdgesFormula_seven, hcard]
  decide

/-- Directed seven-vertex counterexample to `paperMaxEdgesFormula`: there exists an oriented
$(2,3)$-cordial digraph `D` on `Fin 7` whose underlying simple graph is connected and whose arc
count is `19 > paperMaxEdgesFormula 7 = 18`. -/
theorem counterexample_digraph_paperMaxEdgesFormula_seven :
    ∃ D : Digraph (Fin 7),
      D.IsOriented ∧ D.toSimpleGraphInclusive.Connected ∧ IsTwoThreeCordialDigraph D ∧
        D.arcCount = 19 ∧ paperMaxEdgesFormula 7 < D.arcCount := by
  classical
  obtain ⟨G, hconn, horient, hcard, hlt⟩ := counterexample_paperMaxEdgesFormula_seven
  obtain ⟨D, hD, hcord⟩ := isTwoThreeOrientable_iff_exists_orientation.mp horient
  have harc : D.arcCount = 19 := by
    rw [hD.arcCount_eq_card_edgeFinset, ← ncard_edgeSet_eq_card_edgeFinset, hcard]
  refine ⟨D, hD.isOriented, ?_, hcord, harc, ?_⟩
  · rwa [hD.toSimpleGraphInclusive_eq]
  · rwa [harc, ← hcard]

end Papers.arxiv_2012_10591
