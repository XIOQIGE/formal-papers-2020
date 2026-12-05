# An Improved Lower Bound on Multicolor Ramsey Numbers (`arxiv-2009.12020`)

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of:

> Yuval Wigderson, *An improved lower bound on multicolor Ramsey numbers*,
> *Proceedings of the American Mathematical Society* **149** (2021), 2371–2374.
> DOI: [10.1090/proc/15447](https://doi.org/10.1090/proc/15447), arXiv:[2009.12020v2](https://arxiv.org/abs/2009.12020v2).

Source file: `main.tex`.

## Source & Attribution

- **Title**: *An improved lower bound on multicolor Ramsey numbers*
- **Author(s)**: Yuval Wigderson
- **Source**: [https://arxiv.org/abs/2009.12020](https://arxiv.org/abs/2009.12020) (version pinned: [`arXiv:2009.12020v2`](https://arxiv.org/abs/2009.12020v2), 2020-12-09; DOI: [10.1090/proc/15447](https://doi.org/10.1090/proc/15447))
- **Copyright**: Copyright © 2020 Yuval Wigderson (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2009_12020/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Module Architecture

- `Papers/arxiv_2009_12020/ConlonFerberGraph.lean` — Binary Conlon–Ferber construction over $\mathbb{F}_2$:
  - `Papers.arxiv_2009_12020.evenWeightSubmodule`: the $\mathbb{F}_2$-linear subspace $V = \{v \in \mathbb{F}_2^t \mid 2 \mid \mathrm{wt}(v)\}$ of `Fin t → ZMod 2` using `hammingNorm`, with exact cardinality $2^{t-1}$ (`Papers.arxiv_2009_12020.card_evenWeightSubmodule`) and $\mathbb{F}_2$-rank $t - 1$ (`Papers.arxiv_2009_12020.rank_evenWeightSubmodule`) for $t > 0$.
  - `Papers.arxiv_2009_12020.conlonFerberGraph`: the graph $G_0$ on $V$ with adjacency $u \cdot v = 1$ over $\mathbb{F}_2$, Oddtown $K_t$-freeness for positive even $t$ (`Papers.arxiv_2009_12020.conlonFerberGraph_cliqueFree`), and sharpness counterexamples at $t = 0$ and $t = 3$ (`Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_zero`, `Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_three`).
  - Independent-set counting via totally isotropic $\mathbb{F}_2$-subspaces: explicit non-asymptotic upper bound $(t + 1)^2 2^{\lfloor (5t^2 + 6t)/8 \rfloor}$ (`Papers.arxiv_2009_12020.card_indepSet_conlonFerberGraph_le`, `Papers.arxiv_2009_12020.natCard_indepSet_conlonFerberGraph_le`) and asymptotic bound $2^{5t^2/8 + o(t^2)}$ (`Papers.arxiv_2009_12020.exists_isLittleO_natCard_indepSet_conlonFerberGraph`), valid for all $t \in \mathbb{N}$.
- `Papers/arxiv_2009_12020/RandomBlowup.lean` — Random blowup $(m + 2)$-coloring and multicolor Ramsey lower bounds:
  - `Papers.arxiv_2009_12020.WigdersonSample`, `Papers.arxiv_2009_12020.wigdersonMeasure`: finite sample space of $m$ blowup maps $\mathrm{Fin}\,N \to V$ paired with a fallback $2$-labeling $E(K_N) \to \mathrm{Fin}\,2$, equipped with `ProbabilityTheory.uniformOn Set.univ`, together with mutual independence and uniform marginals (`Papers.arxiv_2009_12020.indepFun_wigdersonSample_fst_snd`, `Papers.arxiv_2009_12020.iIndepFun_wigdersonSample_blowup`, `Papers.arxiv_2009_12020.map_wigdersonSample_blowup`, `Papers.arxiv_2009_12020.iIndepFun_wigdersonSample_fallback`, `Papers.arxiv_2009_12020.map_wigdersonSample_fallback`).
  - `Papers.arxiv_2009_12020.wigdersonColoring`: canonical `SimpleGraph.EdgeLabeling (⊤ : SimpleGraph (Fin N)) (Fin (m + 2))` assigning the minimum blowup index $i \in \mathrm{Fin}\,m$ with $\{f_i(x), f_i(y)\} \in E(G_0)$, or else the random fallback color in $\{m + 1, m + 2\}$.
  - Deterministic $K_t$-freeness of the first $m$ color classes (`Papers.arxiv_2009_12020.wigdersonColoring_labelGraph_castAdd_cliqueFree`), explicit finite union bound (`Papers.arxiv_2009_12020.wigdersonMeasure_not_cliqueFree_le`), sub-threshold and exact-order $N(t) = 2^{3mt/8 + t/2 - o(t)}$ random blowup theorems (`Papers.arxiv_2009_12020.exists_isLittleO_wigdersonColoring_cliqueFree_prob_pos`, `Papers.arxiv_2009_12020.exists_isLittleO_wigderson_main`, `Papers.arxiv_2009_12020.exists_isLittleO_wigdersonMeasure_not_cliqueFree_tendsto_zero`), the $m = \ell - 2$ substitution (`Papers.arxiv_2009_12020.wigderson_exponent_sub_two`), the main multicolor Ramsey bound $r(t; \ell) \ge (2^{3\ell/8 - 1/4})^{t - o(t)}$ (`Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_wigderson`, `Papers.arxiv_2009_12020.exists_isLittleO_eventually_multicolorCliqueRamsey_wigderson`), three- and four-color specializations (`Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_three`, `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_four`), and a joint intended-domain non-vacuity witness at $(t, m, \ell, N) = (4, 2, 4, 6)$ (`Papers.arxiv_2009_12020.exists_wigderson_four_color_nonvacuous_witness`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Theorem 1 (lines 51–56) | `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_wigderson`, `Papers.arxiv_2009_12020.exists_isLittleO_eventually_multicolorCliqueRamsey_wigderson` | Proved on canonical `SimpleGraph.multicolorCliqueRamsey (κ := Fin ℓ) (fun _ ↦ t)` for all $\ell \ge 2$ and all $t > 0$. |
| Even-weight subspace $V \subset \mathbb{F}_2^t$ & graph $G_0$ (line 63) | `Papers.arxiv_2009_12020.evenWeightSubmodule`, `Papers.arxiv_2009_12020.card_evenWeightSubmodule`, `Papers.arxiv_2009_12020.rank_evenWeightSubmodule`, `Papers.arxiv_2009_12020.conlonFerberGraph` | Submodule of `Fin t → ZMod 2` via `hammingNorm`; $\lvert V \rvert = 2^{t-1}$ and $\dim_{\mathbb{F}_2} V = t - 1$ for $t > 0$. |
| Lemma 2 (lines 65–70) | `Papers.arxiv_2009_12020.conlonFerberGraph_cliqueFree` | Proved for $0 < t$ and $\mathrm{Even}\,t$ (matching lines 38 and 63); both hypotheses proved sharp (`Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_zero`, `Papers.arxiv_2009_12020.not_conlonFerberGraph_cliqueFree_three`). |
| Lemma 3 (lines 72–77) | `Papers.arxiv_2009_12020.card_indepSet_conlonFerberGraph_le`, `Papers.arxiv_2009_12020.natCard_indepSet_conlonFerberGraph_le`, `Papers.arxiv_2009_12020.exists_isLittleO_natCard_indepSet_conlonFerberGraph` | Proved under standard Lean axioms for all $t \in \mathbb{N}$ (generalizing $\mathrm{Even}\,t$). |
| Random $(m+2)$-coloring $\chi$ of $E(K_N)$ (lines 79–81) | `Papers.arxiv_2009_12020.WigdersonSample`, `Papers.arxiv_2009_12020.wigdersonMeasure`, `Papers.arxiv_2009_12020.wigdersonColoring`, `Papers.arxiv_2009_12020.ne_of_wigdersonColoring_get_eq_castAdd` | Uniform measure `ProbabilityTheory.uniformOn Set.univ` with verified independence and uniform marginals. |
| Theorem 4 (lines 83–85 & 89–112) | `Papers.arxiv_2009_12020.wigdersonColoring_labelGraph_castAdd_cliqueFree`, `Papers.arxiv_2009_12020.wigdersonMeasure_not_cliqueFree_le`, `Papers.arxiv_2009_12020.exists_isLittleO_wigdersonColoring_cliqueFree_prob_pos`, `Papers.arxiv_2009_12020.exists_isLittleO_wigderson_main`, `Papers.arxiv_2009_12020.exists_isLittleO_wigdersonMeasure_not_cliqueFree_tendsto_zero` | Positive $K_t$-free probability and $o(1)$ bad-event decay for positive even $t$ (Section 2 setup); Ramsey bound $r(t; m+2) \ge 2^{3mt/8 + t/2 - o(t)}$ proved unconditionally for all $t > 0$. |
| Remark ($m = \ell - 2$, lines 86–88) | `Papers.arxiv_2009_12020.wigderson_exponent_sub_two` | Exact algebraic exponent identity for $\ell \ge 2$. |
| Specializations $m = 1$ ($\ell = 3$) & $m = 2$ ($\ell = 4$) (lines 114–117) | `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_three`, `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_four` | Explicit $r(t; 3) \ge 2^{7t/8 - o(t)}$ and $r(t; 4) \ge 2^{5t/4 - o(t)}$ bounds for all $t > 0$. |

## Library Dependencies & Shared Infrastructure

- `PaperLib.Combinatorics.Ramsey.DiagonalBounds`: `SimpleGraph.multicolorCliqueRamsey`, `SimpleGraph.multicolorCliqueRamsey_mono`, `SimpleGraph.multicolorCliqueRamsey_comp_equiv`, `SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one`.
- `PaperLib.Combinatorics.ExtremalGraphTheory.RamseyAlteration`: `SimpleGraph.lt_multicolorCliqueRamsey_of_cliqueFree`.
- `Mathlib`: `hammingNorm`, `Submodule`, `Module.finrank`, `SimpleGraph`, `SimpleGraph.CliqueFree`, `SimpleGraph.IsIndepSet`, `SimpleGraph.EdgeLabeling`, `ProbabilityTheory.uniformOn`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`, `Asymptotics.IsLittleO`.
