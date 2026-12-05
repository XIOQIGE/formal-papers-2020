# Symbolic Powers in Weighted Oriented Graphs (`arXiv:2006.16748v1`)

Lean 4 formalization of **Mousumi Mandal and Dipak Kumar Pradhan**, *"Symbolic powers in weighted oriented graphs"*, `arXiv:2006.16748v1` (https://arxiv.org/abs/2006.16748; *International Journal of Algebra and Computation*, 2021).

All definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and proofs in the compiled source (`main.tex`) are formalized in `namespace Papers.arxiv_2006_16748` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conjecture hypotheses.

## Mathematical Scope & Overview

Let $D = (V(D), E(D))$ be a finite weighted oriented graph with underlying simple graph $G$, vertex weights $w : V(D) \to \mathbb{N}_{\ge 1}$, nontrivial-weight locus $V^+ = \{x \in V(D) \mid w(x) \neq 1\}$, and weighted edge ideal $I(D) = (\{x_u x_v^{w(v)} \mid (u, v) \in E(D)\}) \subseteq K[X_v \mid v \in V(D)]$ over a field $K$. Because $I(D)$ can possess embedded associated primes (whenever $V(D)$ itself is a strong vertex cover), the paper defines the $k$-th symbolic power via **all** associated primes:

$$
I^{(k)} = \bigcap_{\mathfrak{p} \in \mathrm{Ass}(I)} (I^k R_{\mathfrak{p}} \cap R).
$$

This formalization establishes:

1. **Symbolic Powers via Associated Primes & Monomial Primary Decompositions (Section 2)**:
   - Localization-saturation equivalence for $I^{(k)}$ (`symbolicPower`, `symbolicPower_eq_iInf_saturationBy`), containment $I^k \subseteq I^{(k)}$, multiplicative subadditivity $I^{(a)} I^{(b)} \subseteq I^{(a + b)}$, irreducible pure-power primary decompositions over fields (`symbolicPower_eq_finset_inf_purePowerIdeal_pow`), edge-ideal minimal-cover symbolic powers (`edgeIdeal_eq_iInf_minimalVertexCover`, `symbolicPower_edgeIdeal_eq_iInf_minimalVertexCover_pow`, Lemma 2.1), and squarefree / edge-ideal symbolic monomial membership (`monomial_mem_symbolicPower_squarefree_iff`, `monomial_mem_symbolicPower_edgeIdeal_iff`, Lemma 2.2).
   - Initial degree $\alpha(I)$ (`initialDegree`), Waldschmidt constant $\widehat{\alpha}(I) = \lim_{s \to \infty} \alpha(I^{(s)}) / s$ (`waldschmidtConstant`), and existence/infimum characterization of the limit for nonzero monomial ideals via Fekete's subadditivity lemma (`tendsto_waldschmidtConstant`).
   - Directed vertex covers (`IsVertexCoverD`, `IsMinimalVertexCoverD`, Remark 2.4), layered vertex covers $L_1(C), L_2(C), L_3(C)$ (`coverLayer3_eq_empty_iff_isMinimalVertexCoverD`, Lemma 2.7), strong vertex covers (`IsStrongVertexCover`), minimal-strong property (`HasMinimalStrongProperty`, `hasMinimalStrongProperty_of_sinks`, Lemma 2.10), Pitones–Reyes–Toledo's irredundant irreducible primary decomposition $I(D) = \bigcap_C I_C$ and associated-prime characterization (`weightedEdgeIdeal_eq_iInf_strongCoverIdeal`, `isMinimalPrimaryDecomposition_weightedEdgeIdeal`, `infIrred_strongCoverIdeal`, `mem_associatedPrimes_weightedEdgeIdeal_iff`, Lemma 2.11 & Corollary 2.12), equivalence with minimal vertex covers of $G$ when elements of $V^+$ are sinks (`isStrongVertexCover_iff_isMinimalVertexCover_of_sinks`), and naturally oriented unicyclic subdigraph covers (`IsNaturallyOrientedUnicyclic`, bridged to `SimpleGraph.IsUnicyclic`).

2. **Equality of Ordinary and Symbolic Powers & Weight Substitution (Section 3)**:
   - Equality $I(D)^{(k)} = I(D)^k$ when $V(D)$ is a strong vertex cover (`symbolicPower_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ`, Lemma 3.1), for weighted oriented graphs partitioned into naturally oriented unicyclic subdigraphs whose vertices of degree $> 1$ have nontrivial weight (`symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition`, Corollary 3.2), and for orientations of $K_n$ containing a naturally oriented Hamiltonian cycle with all weights $\neq 1$ (`symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle`, `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle`, Corollary 3.3).
   - Irredundant irreducible power intersection $I(D)^{(m)} = \bigcap_C I_C^m$ (`symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks`, `symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks`, Theorem 3.4) and minimal monomial generator structure (`monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks`, `exists_eq_sinkWeightedExponent_of_mem_minimalMonomialExponents_symbolicPower_of_sinks`, Proposition 3.5) when elements of $V^+$ are sinks.
   - Weight-substitution $K$-algebra endomorphism $\Phi : X_u \mapsto X_u^{w(u)}$ (`weightSubstitutionAlgHom`, Notation 3.6) and the pushforward theorem $\Phi(I(G)^k) = I(D)^k$ and $\Phi(I(G)^{(k)}) = I(D)^{(k)}$ whenever elements of $V^+$ are sinks (`map_weightSubstitutionAlgHom_edgeIdeal_pow`, `map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal`, Theorem 3.7).
   - Undirected and weighted symbolic power decompositions, initial degrees $\alpha(I(D)^{(s)})$, and Waldschmidt constants $\widehat{\alpha}(I(D))$ for bipartite graphs (`symbolicPower_weightedEdgeIdeal_eq_pow_of_isBipartite`, Corollary 3.8), unicyclic graphs with an odd cycle $C_{2n+1}$ (Proposition 3.9), complete graphs $K_n$ (Proposition 3.10, with the implicit standing hypothesis $n \ge 3$ made explicit on the initial-degree and Waldschmidt formulas `(n - 1) / (n - 2)` when $V^+ \neq \emptyset$), the two weighted 5-cycle orientations $D_1, D_2$ of Remark 3.11 / Figure 1 (`fig1Digraph1`, `fig1Digraph2`), and 1-clique sums of two odd cycles $C_{2n+1}$ (Proposition 3.12).

3. **Castelnuovo–Mumford Regularity on Weighted Oriented Odd Cycles (Section 4)**:
   - For an orientation $D$ of $C_{2n+1}$ ($n \ge 1$) whose nontrivial-weight set $V^+ \neq \emptyset$ consists of sinks, with $w_v = \max_{x \in V^+} w(x)$ (`maxNonTrivialWeight`), $w = \sum_{x \in V^+} (w(x) - 1)$ (`excessWeightSum`), and $c = \prod_{x \notin V^+} X_x \prod_{x \in V^+} X_x^{w(x)}$ (`oddCycleWeightedMonomial`):
     - Non-containment $\mathfrak{m}^{(t - 1) w_v + w} (c)^t \nsubseteq I(D)^{t(n + 1)}$ for $t \ge 1$ (`pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le`, Lemma 4.1).
     - Annihilation $\mathfrak{m}^{\lfloor s/(n+1) \rfloor w_v + w + 1 - w_v} I(D)^{(s)} \subseteq I(D)^s$ for all $s \in \mathbb{N}$ and $\mathfrak{m}^{(\lfloor s/(n+1) \rfloor - 1) w_v + w + 1} I(D)^{(s)} \subseteq I(D)^s$ for $s \ge n + 1$ (`pow_idealOfVars_mul_symbolicPower_le_pow`, `pow_idealOfVars_mul_symbolicPower_le_pow_of_ge`, Lemma 4.2).
     - Symbolic regularity bound $\mathrm{reg}(I(D)^{(s)}) \le \mathrm{reg}(I(D)^s)$ for all $s \in \mathbb{N}$ (`reg_symbolicPower_le_reg_pow_of_oddCycle`, Theorem 4.3).
     - Exact graded subquotient regularity $\mathrm{reg}(I(D)^{(s)} / I(D)^s) = (s - n - 1)(1 + w_v) + 2w + 2n + 1$ for $s \ge n + 1$ (`reg_idealSubquotient_symbolicPower_pow_of_oddCycle`, Theorem 4.4).
     - Equality $\mathrm{reg}(I(D)^{(s)}) = \mathrm{reg}(I(D)^s)$ for all $s \in \mathbb{N}$ when $|V^+| = 1$ (`reg_symbolicPower_eq_reg_pow_of_oddCycle_singleton`, Corollary 4.5).

## Module Map

- `Papers/arxiv_2006_16748/AssociatedSymbolicPower.lean` — Symbolic powers via `Submodule.associatedPrimes`, pure-power monomial primary decompositions, Lemmas 2.1 & 2.2, and Stanley–Reisner / edge-ideal symbolic membership.
- `Papers/arxiv_2006_16748/WaldschmidtConstant.lean` — Homogeneous initial degree `initialDegree`, `waldschmidtConstant`, and convergence via Fekete's subadditivity lemma.
- `Papers/arxiv_2006_16748/StrongVertexCover.lean` — Directed vertex covers, strong vertex covers, primary decomposition of `MvPolynomial.weightedEdgeIdeal`, sink/source specializations, and naturally oriented unicyclic digraphs.
- `Papers/arxiv_2006_16748/WeightedSymbolicPowers.lean` — Lemma 3.1, Corollaries 3.2 & 3.3, Theorem 3.4, Proposition 3.5, `weightSubstitutionAlgHom` (Notation 3.6), and Theorem 3.7.
- `Papers/arxiv_2006_16748/UndirectedGraphSymbolic.lean` — Undirected symbolic power decompositions for bipartite graphs, odd cycles, and unicyclic graphs with an odd cycle.
- `Papers/arxiv_2006_16748/CompleteCliqueSymbolic.lean` — Undirected symbolic power decompositions for complete graphs $K_n$ and 1-clique sums of two odd cycles.
- `Papers/arxiv_2006_16748/WaldschmidtUnicyclicComplete.lean` — Weighted cycle monomials, Corollary 3.8 (bipartite graphs), Proposition 3.9 (unicyclic graphs), Proposition 3.10 (complete graphs), and concrete witnesses.
- `Papers/arxiv_2006_16748/WaldschmidtCliqueSum.lean` — Remark 3.11 & Figure 1 (`fig1Digraph1`, `fig1Digraph2`), Proposition 3.12 (1-clique sums of two odd cycles), and concrete witnesses.
- `Papers/arxiv_2006_16748/OddCycleConductor.lean` — Section 4 odd-cycle weight invariants, weighted cycle monomial `oddCycleWeightedMonomial`, Lemma 4.1, and Lemma 4.2.
- `Papers/arxiv_2006_16748/OddCycleRegularity.lean` — Graded ideal subquotients in `TauCeti.GradedModuleCat`, Theorem 4.3, Theorem 4.4, Corollary 4.5, and concrete odd-cycle witnesses.

## Formalization Notes

- **Authors**: Mousumi Mandal, Dipak Kumar Pradhan
- **Source**: https://arxiv.org/abs/2006.16748 (`arXiv:2006.16748v1`)

1. **Proposition 3.10 (`main.tex:422-433`, with the Section 3 standing assumption $V^+ \neq \emptyset$ at `main.tex:334`)**: For an orientation $D$ of the complete graph $K_n$ whose nontrivial-weight vertices $V^+$ are sinks, the symbolic power decomposition `symbolicPower_weightedEdgeIdeal_complete_eq_iSup` holds for all $n \ge 2$ (`hn : 2 ≤ n`), whereas the closed-form initial-degree and Waldschmidt-constant formulas in `initialDegree_symbolicPower_weightedEdgeIdeal_complete` and `waldschmidtConstant_weightedEdgeIdeal_complete` require $n \ge 3$ (`hn : 3 ≤ n`) together with $V^+ \neq \emptyset$ (`hne : (nonTrivialVertices w).Nonempty`). At $n = 2$, the denominator $n - 2$ in $\lceil s / (n - 2) \rceil$ and $(n - 1) / (n - 2)$ vanishes, and for the single directed edge $0 \to 1$ with sink weight $w(1) = 2$ one has $I(D)^{(1)} = I(D) = (x_0 x_1^2)$ of initial degree $3$ and Waldschmidt constant $3$. Requiring $n \ge 3$ makes the implicit domain of Proposition 3.10(2) explicit while preserving the full result for every $n \ge 3$.
2. **Corollary 3.3 (`main.tex:326-332`)**: `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle` and `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle` state $n \ge 3$ (`hm : 3 ≤ m` / `hn : 3 ≤ n`) explicitly so that the orientation of $K_n$ can contain a directed simple Hamiltonian cycle (a simple oriented $K_2$ has only one directed edge and no directed 2-cycle).

## Source & Attribution

- **Title**: *Symbolic powers in weighted oriented graphs*
- **Author(s)**: Mousumi Mandal, Dipak Kumar Pradhan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2006.16748 (`arXiv:2006.16748v1`); International Journal of Algebra and Computation, 2021
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
