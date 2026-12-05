# Local-to-Global Contraction in Simplicial Complexes (`arXiv:2012.14317v1`)

Lean 4 formalization of Heng Guo and Giorgos Mousa, *Local-to-Global Contraction in Simplicial Complexes* (`arXiv:2012.14317v1`, 28 Dec 2020), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Local-to-Global Contraction in Simplicial Complexes*
- **Author(s)**: Heng Guo, Giorgos Mousa
- **Copyright**: Copyright © 2020 Heng Guo, Giorgos Mousa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14317 (`arXiv:2012.14317v1`); arXiv cs.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes all definitions, preliminary identities, theorems, propositions, lemmas, and corollaries of Sections 2–4 of `arXiv:2012.14317v1` under standard Lean axioms.
- **Clarified hypotheses and notation**:
  - In Theorem 1 (`alevLau_secondEigenvalue_le`), Theorem 4, Corollary 5, and Proposition 7, the spectral parameters $a_i$ satisfy $a_i \le 1$ (without $a_i \le 1$, e.g. $a = (2, 2)$ holds on disconnected 3-complexes such as two disjoint triangles where $\lambda_2(P_3^\vee) = 1$, exceeding the stated bounds); in Theorem 4, Corollary 5, and Proposition 7 they additionally satisfy $-1 < a_i$ (and $a_i < 1$ in the closed-form recurrence) so that $s_i = \frac{2}{1 + a_i} \ge 1$ is well-defined and positive.
  - In Corollary 5 and Corollary 6, lower-dimensional links $S \in \mathcal{C}(m)$ ($m < d - 2$) satisfy the connectivity condition $\lambda_2(G_S) < 1$ required by Oppenheim's trickling-down theorem (Theorem 2).
  - In Corollary 10 (Section 4), the upper dimension symbol $r$ in the source statement is normalized to $d$ (`C.dim`), giving $2 \le k \le d$ for $P_k^\vee$ and $1 \le k \le d - 1$ for $P_k^\wedge$. For the down-up walk (`modLogSobolevConst_downUpWalk_ge`), `Nontrivial (C.Face k)` (automatic whenever $k < d$, and holding at $k = d$ whenever $\mathcal{C}$ has at least two maximal faces) ensures the set of non-constant positive functions is nonempty so the infimum defining $\rho(P_k^\vee)$ is taken over a nonempty domain.
  - In Proposition 7, the level index $k$ ranges over $2 \le k \le d$ (where $0 \le k - 2 \le d - 2$), matching $\gamma_k = 1 / v_{k-2}$ and $\gamma_{k,\mathrm{AL}} = 1 - \frac{1}{k}\prod_{i=0}^{k-2}(1 - a_i)$ in equations (18)–(19) and the paper's proof.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2012_14317.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2012_14317/Preliminaries.lean` | Pure weighted simplicial complexes, recursive face weights $w$, level distributions $\pi_k$, links $\mathcal{C}_S$, up/down operators $P_k^\uparrow, P_k^\downarrow$, exchange walks $P_k^\wedge, P_k^\vee$, local walks $G_S$, Dirichlet energy identities (equations (4)–(5)), and cospectrality |
| `Papers/arxiv_2012_14317/LocalSpectralExpanders.lean` | $(a_0,\dots,a_{d-2})$-local-spectral expanders, link heredity, Alev–Lau's theorem (Theorem 1), and link variance contraction (equation (13)) |
| `Papers/arxiv_2012_14317/TricklingDownLink.lean` | Oppenheim's trickling-down theorem on simplicial complex links (Theorem 2) |
| `Papers/arxiv_2012_14317/EntropyAndMLSI.lean` | Discrete relative entropy, Donsker–Varadhan duality, data-processing inequalities, modified log-Sobolev constant $\rho(P)$ (equation (6)), and entropy Dirichlet form bounds (equations (7)–(8)) |
| `Papers/arxiv_2012_14317/ContractionRecursion.lean` | Scalar contraction recurrence $v_k$ (equation (12)), closed-form product-sum solution (equations (16)–(17)), comparison with Alev–Lau (Lemma 8, Proposition 7), and trickling-down profile bounds |
| `Papers/arxiv_2012_14317/LinkDecomposition.lean` | Two-step link variance and relative entropy decompositions (Lemma 3), one-step link entropy decomposition, and link commutation $P_{S,1}^\uparrow f_S^{(2)} = f_S^{(1)}$ |
| `Papers/arxiv_2012_14317/ContractionMain.lean` | Local-to-global variance contraction (Theorem 4), trickling-down corollaries (Corollaries 5–6), local-to-global relative entropy contraction (Theorem 9), modified log-Sobolev constant bounds (Corollary 10), and complete triangle complex sanity witness |

## Source Correspondence

| Paper Result | Lean Declaration(s) (in `Papers.arxiv_2012_14317`) |
|:--- |:--- |
| Theorem 1 ([AL20]) | `WeightedSimplicialComplex.alevLau_secondEigenvalue_le` |
| Theorem 2 ([Opp18]) | `WeightedSimplicialComplex.tricklingDown_localWalk` |
| Lemma 3 | `WeightedSimplicialComplex.l2Var_eq_sum_link_two_add_levelDown`, `WeightedSimplicialComplex.discreteEntropy_eq_sum_link_two_add_levelDown` |
| Theorem 4 | `WeightedSimplicialComplex.l2Var_contraction_of_isLocalSpectralExpander`, `WeightedSimplicialComplex.secondEigenvalue_downUpWalk_le_of_isLocalSpectralExpander`, `WeightedSimplicialComplex.secondEigenvalue_upDownWalk_le_of_isLocalSpectralExpander` |
| Corollary 5 | `WeightedSimplicialComplex.secondEigenvalue_downUpWalk_le_of_top_link_bound`, `WeightedSimplicialComplex.secondEigenvalue_upDownWalk_le_of_top_link_bound` |
| Corollary 6 | `WeightedSimplicialComplex.secondEigenvalue_downUpWalk_le_one_sub_inv_sq` |
| Proposition 7 | `alevLauEigenvalueBound_le_ourEigenvalueBound` |
| Lemma 8 | `admissible_spectralProfile_ineq` |
| Theorem 9 | `WeightedSimplicialComplex.discreteEntropy_contraction_of_local` |
| Corollary 10 (Section 4) | `WeightedSimplicialComplex.modLogSobolevConst_downUpWalk_ge`, `WeightedSimplicialComplex.modLogSobolevConst_upDownWalk_ge` |
