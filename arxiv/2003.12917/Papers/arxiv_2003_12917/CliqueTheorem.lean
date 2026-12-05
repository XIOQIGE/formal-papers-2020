module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Felix Christian Clemen, "On
   stability of the Erd\H{o}s-Rademacher Problem", arXiv:2003.12917,
   https://arxiv.org/abs/2003.12917. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12917.Defs

import Papers.arxiv_2003_12917.StructureTheorem
import Papers.arxiv_2003_12917.CliqueConstruction

/-!
# Proof of Conjecture 2 (`conjKatona2`) for `arXiv:2003.12917` (`Katona.tex:183-186, 312-380`)

Proof of the generalized Xiao–Katona conjecture `conjKatona2` for `(r + 1)`-cliques with
`t_r(n) + 1` edges and empty `(r + 1)`-clique intersection, its explicit formula variant
`conjKatona2_formula`, and the unconditional non-vacuity witness `conjKatona2_nonvacuous`.
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

/-- **Formula form of Conjecture 2** (`Katona.tex:183-186, 312-380`):
for `2 ≤ r` and sufficiently large `n`, any `n`-vertex graph with `t_r(n) + 1` edges and empty
`(r + 1)`-clique intersection contains at least `g3CliqueFormula n r` copies of `K_{r+1}`. -/
theorem conjKatona2_formula (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        #G.edgeFinset = turanNumber n r + 1 →
        (⋂ C ∈ G.cliqueFinset (r + 1), (C : Set V)) = ∅ →
        g3CliqueFormula n r ≤ #(G.cliqueFinset (r + 1)) := by
  obtain ⟨N₁, hN₁⟩ := propositionmainclique r 1 2 hr (by omega) (by omega)
  refine ⟨max N₁ (3 * r), fun n hn V _ _ G _ hcard hedge hinter ↦ ?_⟩
  have hne : (G.cliqueFinset (r + 1)).Nonempty := by
    by_contra hemp
    have hcf : G.CliqueFree (r + 1) := fun C hC ↦
      hemp ⟨C, mem_cliqueFinset_iff.mpr hC⟩
    have hle := hcf.card_edgeFinset_le
    rw [hcard, hedge] at hle
    omega
  have hcov : 2 ≤ cliqueCoveringNumber G (r + 1) :=
    (cliqueCoveringNumber_ge_two_iff_empty_inter G hne).mpr hinter
  obtain ⟨H, hHdec, hHfam, hHclq⟩ :=
    hN₁ n (le_trans (le_max_left _ _) hn) V G hcard hedge hcov
  have hlow := @g3CliqueFormula_le_card_cliqueFinset_of_familyH _ _ _ H hHdec _ hr
    (by rw [hcard]; omega) hHfam
  rw [hcard] at hlow
  exact hlow.trans hHclq

/-- **Conjecture 2** (Balogh–Clemen, `Katona.tex:183-186, 312-380`):
for `2 ≤ r` and sufficiently large `n`, among all `n`-vertex graphs with `t_r(n) + 1` edges and
empty `(r + 1)`-clique intersection, `G₃ = graphG3 n r` minimizes the number of
`(r + 1)`-cliques. -/
theorem conjKatona2 (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n →
        #G.edgeFinset = turanNumber n r + 1 →
        (⋂ C ∈ G.cliqueFinset (r + 1), (C : Set V)) = ∅ →
        #((graphG3 n r).cliqueFinset (r + 1)) ≤ #(G.cliqueFinset (r + 1)) := by
  obtain ⟨N₁, hN₁⟩ := conjKatona2_formula r hr
  refine ⟨max N₁ (2 * r), fun n hn V _ _ G _ hcard hedge hinter ↦ ?_⟩
  rw [card_cliqueFinset_graphG3 hr (by omega)]
  exact hN₁ n (le_trans (le_max_left _ _) hn) V G hcard hedge hinter

/-- **Unconditional non-vacuity witness for `conjKatona2`**: for all `r ≥ 2` and `n ≥ 3 * r`,
`graphG3 n r` on `Fin n` satisfies `|V| = n`, `e(G₃) = t_r(n) + 1`, and empty `(r + 1)`-clique
intersection. -/
theorem conjKatona2_nonvacuous (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        Fintype.card (Fin n) = n ∧
        #G.edgeFinset = turanNumber n r + 1 ∧
        (⋂ C ∈ G.cliqueFinset (r + 1), (C : Set (Fin n))) = ∅ := by
  refine ⟨3 * r, fun n hn ↦ ⟨graphG3 n r, inferInstance, Fintype.card_fin n, ?_, ?_⟩⟩
  · exact card_edgeFinset_graphG3 hr (by omega)
  · exact inter_cliqueFinset_graphG3_eq_empty hr (by omega)

end Papers.arxiv_2003_12917
