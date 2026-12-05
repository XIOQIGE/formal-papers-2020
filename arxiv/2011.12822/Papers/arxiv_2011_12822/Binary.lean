module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Szymon Stankiewicz,
   "Square-free reducts of words", arXiv:2011.12822, https://arxiv.org/abs/2011.12822v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Words.SquareReduction

/-!
# Binary Uniqueness of Square-Free Reducts

Formalization of Section 2 (`Proposition Binary`) and the binary connected-component count of
$\mathcal{G}_2$ from *Square-free reducts of words* (`arXiv:2011.12822v1`) by Jarosław Grytczuk and
Szymon Stankiewicz.

## Main declarations

- `Papers.arxiv_2011_12822.binarySquareFree_classification`: characterization of nonempty
  square-free words over `Fin 2`.
- `Papers.arxiv_2011_12822.proposition_binary_fin_two` and
  `Papers.arxiv_2011_12822.proposition_binary`: every word over an alphabet of cardinality at
  most `2` has a unique square-free reduct.
- `Papers.arxiv_2011_12822.maxSquareReductCount_binary` and
  `Papers.arxiv_2011_12822.maxSquareReductCount_two`: `maxSquareReductCount 2 n = 1` for every
  `n : ℕ`.
- `Papers.arxiv_2011_12822.card_connectedComponent_binary_graph`: the undirected reduction graph
  over `Fin 2` has exactly `6` connected components.

## Source correspondence

- `main.tex`:
  - `Proposition Binary` (`line 97`): `proposition_binary_fin_two`, `proposition_binary`,
    `binarySquareFree_classification`, `maxSquareReductCount_binary`, `maxSquareReductCount_two`.
  - Section 2.3 (`line 277`, $\mathcal{G}_2$ components):
    `card_connectedComponent_binary_graph`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2011_12822

/-- The six nonempty binary square-free words over `Fin 2`:
`0, 1, 01, 10, 010, 101`. -/
theorem binarySquareFree_classification {w : List (Fin 2)} (hne : w ≠ []) :
    w.IsSquareFree ↔ w ∈ [[0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1]] := by
  rw [List.isSquareFree_fin_two_iff_mem hne, List.binarySquareFreeWords_def]

/-- Every word over `Fin 2` has a unique square-free reduct (`r(W) = 1`). -/
theorem proposition_binary_fin_two (w : List (Fin 2)) : w.squareReductCount = 1 :=
  List.squareReductCount_eq_one_of_card_le_two (by decide) w

/-- Every word over a finite alphabet of size at most `2` has a unique square-free reduct
(`r(W) = 1`). -/
theorem proposition_binary {α : Type*} [Fintype α] (hcard : Fintype.card α ≤ 2) (w : List α) :
    w.squareReductCount = 1 :=
  List.squareReductCount_eq_one_of_card_le_two hcard w

/-- For `k ≤ 2` and every `n : ℕ`, `maxSquareReductCount k n ≤ 1`, with equality whenever
`0 < k` or `n = 0`. -/
theorem maxSquareReductCount_binary {k : ℕ} (hk : k ≤ 2) (n : ℕ) :
    List.maxSquareReductCount k n ≤ 1 :=
  List.maxSquareReductCount_le_one_of_le_two hk n

/-- Over a binary alphabet (`k = 2`), `maxSquareReductCount 2 n = 1` for every length `n : ℕ`. -/
theorem maxSquareReductCount_two (n : ℕ) : List.maxSquareReductCount 2 n = 1 :=
  le_antisymm (List.maxSquareReductCount_le_one_of_le_two le_rfl n)
    (List.one_le_maxSquareReductCount (Or.inl (by decide)))

/-- The undirected binary square-reduction graph `List.squareReductGraph 2` has exactly `6`
connected components. -/
theorem card_connectedComponent_binary_graph :
    Fintype.card (List.squareReductGraph 2).ConnectedComponent = 6 :=
  List.card_connectedComponent_squareReductGraph_two

end Papers.arxiv_2011_12822
