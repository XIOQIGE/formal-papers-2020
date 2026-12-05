# On stability of the Erdős–Rademacher Problem (`arXiv:2003.12917`)

Formalization in Lean 4 of József Balogh and Felix Christian Clemen, *On stability of the
Erdős–Rademacher Problem* (`arXiv:2003.12917`, 2020). All declarations reside in
`namespace Papers.arxiv_2003_12917`, re-exported via
[`Papers/arxiv_2003_12917.lean`](Papers/arxiv_2003_12917/).

## Source & Attribution

- **Title**: *On stability of the Erd\H{o}s-Rademacher Problem*
- **Author(s)**: József Balogh, Felix Christian Clemen
- **Copyright**: Copyright © 2020 József Balogh, Felix Christian Clemen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.12917 (`arXiv:2003.12917`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Covering index in  (`Katona.tex:190`, `arXiv:2003.12917`)**:
   The statement at `Katona.tex:190` literally writes $\tau_r(G) \ge s$, whereas the proof at
   `Katona.tex:239, 244` uses $\tau_{r+1}(G) \ge s$ (the $(r+1)$-clique covering number). Under
   the literal $\tau_r(G) \ge s$ hypothesis, the claim is false (counterexample at $r=2, t=1, s=3$
   for all even $n = 2m \ge 16$ via $T_{n,2}$ plus one edge inside a part, formalized as
   `Papers.arxiv_2003_12917.not_propositionmainclique_literal_tau_r`). We formalize the sharp
   repaired theorem `Papers.arxiv_2003_12917.propositionmainclique` with
   `s ≤ cliqueCoveringNumber G (r + 1)` and prove all downstream theorems
   (`trianglemain`, `conjKatona2`) from it.
2. **Quantifiers in  (`Katona.tex:183-186`, `arXiv:2003.12917`)**:
   The statement at `Katona.tex:185` omits the explicit hypotheses $r \ge 2$ and sufficiently large
   $n \ge n(r)$, both of which are assumed in Construction 3 (`Katona.tex:177-180`) and in the
   proof's application of Theorem `\ref{propositionmainclique}` (`Katona.tex:323`). Our
   formalization `Papers.arxiv_2003_12917.conjKatona2` (and `conjKatona2_formula`) explicitly
   carries `(hr : 2 ≤ r)` and `∃ N : ℕ, ∀ n ≥ N`. (Note also minor typographic slips in
   `Katona.tex`: `Katona.tex:176` writes $t_{r-1}(n)+1$ in prose before $t_r(n)+1$ at lines 178
   and 185; `Katona.tex:178` writes $u_3$ for $u_2$; `Katona.tex:210` writes $r=3$ where
   $r=2$ is meant; and `Katona.tex:222` binds $n, t, r \in \mathbb{N}$ instead of $n, x, r$.)
3. **Comparison between $G_1$ and $G_2$ (`Katona.tex:175`)**:
   Both Construction 1 and Construction 2 achieve the minimum
   `min (minG1Triangles n s t) (minG2Triangles n s t)` (`trianglemain_sharp_G1` at $s=2, t=1$,
   and `trianglemain_sharp_G2` at $s=5, t=1$). Moreover,
   `Papers.arxiv_2003_12917.minG2Triangles_le_minG1Triangles` establishes that
   `minG2Triangles n s t ≤ minG1Triangles n s t` holds universally for all $n$ and $0 < t < s$.

## Coverage Map

| Source Item (`Katona.tex`) | Lean Declaration (`Papers.arxiv_2003_12917.*`) | Module |
| :--- | :--- | :--- |
| Clique covering number $\tau_r(G)$, cross/missing edges, `x`-farness (`L119, L219`) | `IsCliqueCoveringSet`, `cliqueCoveringNumber`, `crossEdges`, `missingCrossEdges`, `IsFarFromPartite` | [`Defs.lean`](Papers/arxiv_2003_12917/Defs.lean) |
| Structural family $\mathcal{H}$ (`L190-204`) | `IsInFamilyH`, `FamilyH` | [`Defs.lean`](Papers/arxiv_2003_12917/Defs.lean) |
| Constructions 1, 2, 3 (`L129-157, L177-181`) | `graphG1`, `minG1Triangles`, `graphG2`, `minG2Triangles`, `graphG3`, `g3CliqueFormula` | [`Defs.lean`](Papers/arxiv_2003_12917/Defs.lean) |
| Conjecture 1  (`L120-127`) | `Katona1Conjecture`, disproved by `not_katona1Conjecture` | [`Defs.lean`](Papers/arxiv_2003_12917/Defs.lean), [`TriangleConstruction.lean`](Papers/arxiv_2003_12917/TriangleConstruction.lean) |
| Supersaturation  (`L220-227`) | `cliquesupersat`, `cliquesupersat_multipartite` | [`Supersaturation.lean`](Papers/arxiv_2003_12917/Supersaturation.lean) |
| Structural theorem  (`L188-201`) | `propositionmainclique`, `not_propositionmainclique_literal_tau_r`, `propositionmainclique_nonvacuous` | [`StructureTheorem.lean`](Papers/arxiv_2003_12917/StructureTheorem.lean) |
| $G_1, G_2$ counts & covering numbers (`L135-157`) | `card_edgeFinset_graphG1`, `cliqueCoveringNumber_graphG1`, `card_cliqueFinset_graphG1`, `card_edgeFinset_graphG2`, `cliqueCoveringNumber_graphG2`, `card_cliqueFinset_graphG2` | [`TriangleConstruction.lean`](Papers/arxiv_2003_12917/TriangleConstruction.lean) |
| Theorem  & sharpness (`L158-161, L175`) | `trianglemain`, `minG2Triangles_le_minG1Triangles`, `trianglemain_sharp_G1`, `trianglemain_sharp_G2`, `trianglemain_nonvacuous` | [`TriangleTheorem.lean`](Papers/arxiv_2003_12917/TriangleTheorem.lean) |
| $G_3$ counts & $\mathcal{H}(r,2,1)$ bound (`L177-181, L323-380`) | `card_edgeFinset_graphG3`, `card_cliqueFinset_graphG3`, `inter_cliqueFinset_graphG3_eq_empty`, `cliqueCoveringNumber_graphG3`, `g3CliqueFormula_le_card_cliqueFinset_of_familyH` | [`CliqueConstruction.lean`](Papers/arxiv_2003_12917/CliqueConstruction.lean) |
| Theorem  (`L183-186`) | `conjKatona2`, `conjKatona2_formula`, `conjKatona2_nonvacuous` | [`CliqueTheorem.lean`](Papers/arxiv_2003_12917/CliqueTheorem.lean) |

## Verification

Verified with `lake build` under Lean 4 (`v4.36.0`), confirming zero `sorry` placeholders and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all modules.
