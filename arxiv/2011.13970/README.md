# Formalization of *Wiener index in graphs with given minimum degree and maximum degree*

Lean 4 formalization of the paper by Alex Alochukwu and Peter Dankelmann (`arXiv:2011.13970`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *Wiener index in graphs with given minimum degree and maximum degree*
- **Author(s)**: Peter Dankelmann, Alex Alochukwu
- **Copyright**: Copyright © 2020 Peter Dankelmann, Alex Alochukwu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.13970 (`arXiv:2011.13970`); DOI: https://doi.org/10.46298/dmtcs.6956; Discrete Mathematics & Theoretical Computer Science, vol. 23 no. 1, Graph Theory (June 3, 2021) dmtcs:6956
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: All formalizable theorems, propositions, lemmas, and asymptotic sharpness constructions from Sections 1–6 (strictly before `\end{document}`) of `7375_Final_updated.tex` (`arXiv:2011.13970`) are formalized on finite `SimpleGraph` carriers and finite projective spaces `ℙ F (Fin 3 → F)`. Section 7 (`\section{Open Problem}`) poses an open question for $2$-connected graphs rather than a theorem.
- **Boundary refinements & errata**: Four minor statement/proof discrepancies identified during formalization (the missing total-weight equality hypothesis in Lemma 1's equality case, the $\Delta = \delta$ boundary in the sharpness constructions of Theorems 1 and 2, and an intermediate proof inequality at $k = 1$ in Theorem 4) are documented in [Formalization Notes](#formalization-notes) and verified with compiling counterexamples and repaired statements in [`Errata.lean`](Papers/arxiv_2011_13970/Errata.lean). Theorem 4's statement holds unconditionally for all $k \ge 1, \ell \ge 2$ and is proved directly without that intermediate step.

## Section-to-Module Mapping

| Source Section & Results | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root module | [`Papers/arxiv_2011_13970.lean`](Papers/arxiv_2011_13970/) | Re-exports all modules below |
| Reusable weighted Wiener / path bounds | [`PaperLib.Combinatorics.SimpleGraph.WeightedDistance`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/WeightedDistance.lean) | `weightedTransmission`, `weightedWienerIndex`, `weightedMeanDist`, `Connected.weightedMeanDist_le`, `Connected.meanDist_le_card_add_one_div_three` |
| Reusable polarity graphs $H_q, H_q'$ | [`PaperLib.Combinatorics.ExtremalGraphTheory.PolarityGraph`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ExtremalGraphTheory/PolarityGraph.lean) | `projectivePolarityGraph`, `deletedPolarityGraph`, `free_cycleGraph_four_deletedPolarityGraph`, `le_dist_deletedPolarityGraph_u_v` |
| Sec. 1 (Prop. 1), Sec. 3 (Lem. 1), Sec. 4 (Thm. 1 upper bound) | [`MaxDegree.lean`](Papers/arxiv_2011_13970/MaxDegree.lean) | `prop1_meanDist_le`, `prop1_meanDist_eq_iff`, `lemma1_weightedMeanDist_le`, `lemma1_weightedMeanDist_eq_iff`, `theo1_maxDegree_meanDist_le`, `theo1_maxDegree_wienerIndex_le` |
| Sec. 4 (Thm. 1 sharpness $G_{n,\Delta,\delta}$) | [`MaxDegreeSharpness.lean`](Papers/arxiv_2011_13970/MaxDegreeSharpness.lean) | `sharpnessGraph1`, `sharpnessGraph1_connected`, `sharpnessGraph1_minDegree`, `sharpnessGraph1_maxDegree`, `theo1_maxDegree_sharpness` |
| Sec. 5 (Thm. 2 triangle-free upper bound) | [`TriangleFree.lean`](Papers/arxiv_2011_13970/TriangleFree.lean) | `theo2_triangleFree_meanDist_le`, `theo2_triangleFree_wienerIndex_le` |
| Sec. 5 (Thm. 2 bipartite sharpness chain) | [`TriangleFreeSharpness.lean`](Papers/arxiv_2011_13970/TriangleFreeSharpness.lean) | `sharpnessGraph2`, `sharpnessGraph2_cliqueFree_three`, `sharpnessGraph2_connected`, `theo2_triangleFree_sharpness` |
| Sec. 6 (Lem. 2 & Thm. 3 $C_4$-free upper bound) | [`C4Free.lean`](Papers/arxiv_2011_13970/C4Free.lean) | `epsDeg`, `lemma2_card_closedBallTwo_ge`, `theo3_c4Free_meanDist_le`, `theo3_c4Free_wienerIndex_le` |
| Sec. 6 (Thm. 4 prime-power $C_4$-free sharpness) | [`C4FreeSharpness.lean`](Papers/arxiv_2011_13970/C4FreeSharpness.lean) | `SharpnessVert4`, `sharpnessGraph4`, `free_cycleGraph_four_sharpnessGraph4`, `theo4_c4Free_sharpness` |
| Source discrepancies & counterexamples | [`Errata.lean`](Papers/arxiv_2011_13970/Errata.lean) | `erratum1_*`, `erratum2_*`, `erratum3_*`, `erratum4_*` |

## Build Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2011_13970'
```

## Formalization Notes

Compiled source checked: `7375_Final_updated.tex` (`arXiv:2011.13970`, strictly prior to `\end{document}` at line 1238). All counterexamples and repaired statements below are formalized in [`Errata.lean`](Papers/arxiv_2011_13970/Errata.lean) and the corresponding section modules.

1. **Section 3, Lemma 1 equality (, line 275)**
   - **Statement discrepancy**: The source states that equality $\mu_c(G) = \frac{N - k}{N - 1}\frac{N + k}{3k}$ holds "if and only if $G$ is a path and $c(v) = k$ for every $v \in V$", omitting the hypotheses $\sum_{v \in V} c(v) = N$ (together with $1 < \sum_{v \in V} c(v)$ required by the Section 3 definition of $\mu_c$ at lines 262–263).
   - **Counterexample**: Take $G = P_2$ (`pathGraph 2`), $k = 1$, $N = 3$, and $c \equiv 1$. Every hypothesis of Lemma 1 (including $1 < \sum c = 2 \le 3$), $G \simeq P_2$, and $c \equiv k$ holds, yet $\mu_c(P_2) = 1 < \frac{4}{3} = \frac{3 - 1}{3 - 1}\frac{3 + 1}{3 \cdot 1}$ (`erratum1_lemma1_equality_counterexample`).
   - **Resolution**: `lemma1_weightedMeanDist_eq_iff` ([`MaxDegree.lean`](Papers/arxiv_2011_13970/MaxDegree.lean)) characterizes equality under $1 < \sum_v c(v)$ as $G \simeq P_n \land (\forall v, c(v) = k) \land \sum_v c(v) = N$ (`erratum1_repaired_witness`).

2. **Section 4, Theorem 1 sharpness construction at $\Delta = \delta$ (, lines 458–469 and 629)**
   - **Statement discrepancy**: The sharpness construction $G_{n,\Delta,\delta}$ is stated for $\Delta \ge \delta$, $n \ge \Delta + \delta + 1$, and $(\delta + 1) \mid (n - \Delta)$. However, when $\Delta = \delta \ge 3$ and $\ell \ge 2$, the $\delta - 1$ vertices of $G_1 \setminus \{v_1\}$ have degree $\Delta - 1 = \delta - 1 < \delta$, while the vertex $u_\ell \in G_\ell$ has degree $\delta + 1 > \Delta$ (since no edge is deleted in $G_\ell$ and the bridge $v_{\ell-1}u_\ell$ is added). Moreover, at $(\delta, \Delta, n, \ell) = (3, 3, 7, 2)$ ($N = 7$), the intermediate proof bound $\frac{7}{2}(N + 1)(n + \delta + 1) < 7n(n - 1)$ at line 629 gives $308 > 294$.
   - **Counterexample**: Formalized generally for all $\delta \ge 3, \ell \ge 2$ (`erratum2_sharpnessGraph1_eq_delta`) and explicitly for $(n, \Delta, \delta, \ell) = (7, 3, 3, 2)$ (`erratum2_sharpnessGraph1_3_3_2`, `erratum2_line629_counterexample`), where $G_{7,3,3}$ has $\delta(G) = 2$ and $\Delta(G) = 4$.
   - **Resolution**: `theo1_maxDegree_sharpness` ([`MaxDegreeSharpness.lean`](Papers/arxiv_2011_13970/MaxDegreeSharpness.lean)) assumes $\delta + 1 \le \Delta$, under which $\delta(G_{n,\Delta,\delta}) = \delta$ and $\Delta(G_{n,\Delta,\delta}) = \Delta$.

3. **Section 5, Theorem 2 sharpness construction at $\Delta = \delta$ (, lines 825–839)**
   - **Statement discrepancy**: The triangle-free sharpness construction $G_{n,\Delta,\delta}$ is stated for $\Delta \ge \delta$, $n \ge \Delta + 3\delta$, and $2\delta \mid (n - \Delta - \delta)$. When $\Delta = \delta \ge 3$ and $\ell \ge 2$, both $v_1 \in G_1$ and $u_\ell \in G_\ell$ acquire a bridge edge without an internal edge deletion, so both have degree $\delta + 1 > \Delta$ and hence $\Delta(G_{n,\delta,\delta}) = \delta + 1 \ne \Delta$.
   - **Counterexample**: Formalized generally for all $\delta \ge 3, \ell \ge 2$ (`erratum3_sharpnessGraph2_eq_delta`) and explicitly on $12$ vertices for $(n, \Delta, \delta, \ell) = (12, 3, 3, 2)$ (`erratum3_sharpnessGraph2_3_3_2`), where the graph is connected and triangle-free with $\delta(G) = 3$ and $\Delta(G) = 4$.
   - **Resolution**: `theo2_triangleFree_sharpness` ([`TriangleFreeSharpness.lean`](Papers/arxiv_2011_13970/TriangleFreeSharpness.lean)) assumes $\delta + 1 \le \Delta$.

4. **Section 6, Theorem 4 proof inequality at $k = 1$ (, line 1182)**
   - **Proof discrepancy**: In the proof of Theorem 4, line 1182 asserts $(n - \theta_\Delta + \theta_\delta)(n + \theta_\delta) \le (n - 1)n$ (multiplied by $\frac{13}{2}$). Whenever $k = 1$ (so $\Delta = \delta + 3$ and $\theta_\Delta = \theta_\delta + 1$), the left-hand factor is $n - \theta_\Delta + \theta_\delta = n - 1$, making $(n - 1)(n + \theta_\delta) > (n - 1)n$ for every $\delta \ge 3$ and $\ell \ge 2$.
   - **Counterexample**: Formalized for all $k = 1$ parameters ($\delta \ge 3, \ell \ge 2$, `erratum4_line1182_k1_counterexample`) and concretely at the prime-power instance $\delta = 3, q = 4, \Delta = 6, k = 1, \ell = 2, n = 41$ ($\theta_\Delta = 21, \theta_\delta = 20$), where $(n - \theta_\Delta + \theta_\delta)(n + \theta_\delta) = 2440 > 1640 = (n - 1)n$ (`erratum4_line1182_concrete_witness`).
   - **Resolution**: The statement of Theorem 4 itself holds unconditionally for all $k \ge 1$ and $\ell \ge 2$. `theo4_c4Free_sharpness` ([`C4FreeSharpness.lean`](Papers/arxiv_2011_13970/C4FreeSharpness.lean)) proves the bound directly for all $k \ge 1, \ell \ge 2$ via a $1$-Lipschitz potential and shifted polynomial identity bypassing line 1182, illustrated at $k = 1$ in `erratum4_theo4_holds_at_k1`.
