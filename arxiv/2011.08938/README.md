# The Adjacency Spectra of Some Families of Minimally Connected Prime Graphs (`arXiv:2011.08938`)

Formalization in Lean 4 of Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, and
Dawei Shen, *The Adjacency Spectra of Some Families of Minimally Connected Prime Graphs*
(`arXiv:2011.08938`, Publication Date: 2020-11-17).

## Formalization Notes

This file documents the two compiled statement discrepancies identified during the formalization of
Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, and Dawei Shen,
*The Adjacency Spectra of Some Families of Minimally Connected Prime Graphs*
(`arXiv:2011.08938`, Publication Date: 2020-11-17, https://arxiv.org/abs/2011.08938) in
`Adjacency_Spectra_Paper.tex`.
Both discrepancies are minor and local: in each case, the Lean 4 formalization proves a
counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
alongside the repaired true statement and all downstream results.

---

### 1. Printed $8 \times 8$ Adjacency Matrix of $A(S(4,3))$ (Section 2)

- **Source location**: `Adjacency_Spectra_Paper.tex:649-658`
  (Section 2 example following Theorem , `arXiv:2011.08938`).
- **Source display**: The printed $8 \times 8$ matrix for $A(S(4,3))$ displays `0` at the 1-based
  entries $(4,5)$ and $(5,4)$ (0-based `(3,4)` and `(4,3)`), which correspond to the bridge edge
  between $K_4$ and $K_3$ inside $B_{4,3}$ (compare the immediately adjacent display of $A(B_{4,3})$
  at lines 662–671, where entries $(4,5)$ and $(5,4)$ are `1`, and Figure 1(ii) at lines 231–291,
  where edge `n9/n10` is present).
- **Note**: With the $(4,5)$ and $(5,4)$ entries set to `0`, row 8 of the printed matrix equals
  the sum of rows 4 and 5, making the printed matrix singular ($\det = 0$) and contradicting the
  stated value $\det A(S(4,3)) = -19$ at `Adjacency_Spectra_Paper.tex:683`.
- **Lean counterexample & repair** (`Papers/arxiv_2011_08938/Determinants.lean`):
  - `Papers.arxiv_2011_08938.printedSuspensionFourThreeMatrix` encodes the literal $8 \times 8$
    display from lines 649–658.
  - `Papers.arxiv_2011_08938.det_printedSuspensionFourThreeMatrix_eq_zero` proves that its
    determinant is `0` (via the explicit null vector `![0, 0, 0, 1, 1, 0, 0, -1]`).
  - `Papers.arxiv_2011_08938.printedSuspensionFourThreeMatrix_det_ne_adjMatrix_suspensionGraph`
    proves its determinant disagrees with `((suspensionGraph 4 3 _ _).adjMatrix ℤ).det`.
  - `Papers.arxiv_2011_08938.printedSuspensionFourThreeMatrix_eq_ite_adjMatrix_suspensionGraph`
    verifies entrywise equality with the reindexed adjacency matrix of `suspensionGraph 4 3` at
    every entry except `(3, 4)` and `(4, 3)`.
  - `Papers.arxiv_2011_08938.det_adjMatrix_suspensionGraph_four_three` and
    `Papers.arxiv_2011_08938.det_adjMatrix_suspensionGraph` prove the true values
    $\det A(S(4,3)) = -19$ and $\det A(S(m,n)) = (-1)^{m+n}(4mn - 5(m+n) + 6)$ for all
    $m, n \ge 1$.

---

### 2. Printed Multiplicity of `-1` in $\mathrm{Spec}(\tilde{R}_n)$ for $n > 0$ (Section 4)

- **Source location**: `Adjacency_Spectra_Paper.tex:1195`
  (Section 4, final spectrum theorem display for $\tilde{R}_n$, `arXiv:2011.08938`), together with
  matching typographical slips in the proof of Theorem 
  (`Adjacency_Spectra_Paper.tex:1158`, writing `(x+1)^{n-5}` while the theorem statement at line
  1153 correctly writes `(x+1)^n`) and the proof of the final spectrum theorem
  (`Adjacency_Spectra_Paper.tex:1210`, writing `\ge n-5` and shifting the cubic to
  `x^3+(4-n)x^2+(2-n)x+(3n-13)`).
- **Source statement**: For `n > 0`, the spectrum display at line 1195 lists the multiplicity of
  `-1` in $\mathrm{Spec}(\tilde{R}_n)$ as `n - 5`.
- **Note**: By definition (`Adjacency_Spectra_Paper.tex:976`), $\tilde{R}_n$ has
  $\lvert V(\tilde{R}_n)\rvert = n + 5$ vertices, not $n$ vertices. By Lemma
   (`Adjacency_Spectra_Paper.tex:859`), the multiplicity
  of `-1` is $\lvert V(\tilde{R}_n)\rvert - 5 = (n + 5) - 5 = n$, which matches the factor
  $(x + 1)^n$ in Theorem  (`Adjacency_Spectra_Paper.tex:1153`).
  With the printed `n - 5`, the multiplicities sum to $1 + 1 + 1 + (n - 5) + 1 + 1 = n \ne n + 5$
  (and $n - 5$ is negative for $1 \le n \le 4$, where e.g. $\tilde{R}_1$ on $6$ vertices has `-1`
  multiplicity $1$).
- **Lean counterexample & repair** (`Papers/arxiv_2011_08938/ReseminantSpectrum.lean`):
  - `Papers.arxiv_2011_08938.eigenvalueMultiplicity_tildeRGraph_neg_one_ne_sub_five` proves for
    every $n : \mathbb{N}$ with $0 < n$ that `(tildeRGraph n).eigenvalueMultiplicity (-1) ≠ n - 5`
    (holding both when $1 \le n \le 4$ under natural-number subtraction and for all $n \ge 5$).
  - `Papers.arxiv_2011_08938.tildeRGraph_printed_spec_mult_sum_ne` proves for every $n > 0$ that
    `1 + 1 + 1 + (n - 5) + 1 + 1 ≠ Fintype.card (Fin (n + 5))`.
  - `Papers.arxiv_2011_08938.tildeRGraph_one_spectrum_witness` verifies concretely for
    $\tilde{R}_1$ (`6` vertices, `8` edges, $\det A(\tilde{R}_1) = -5$) that the `-1` multiplicity is
    `1 ≠ 1 - 5`.
  - `Papers.arxiv_2011_08938.charpoly_adjMatrix_tildeRGraph`,
    `Papers.arxiv_2011_08938.spectrum_tildeRGraph_pos`, and
    `Papers.arxiv_2011_08938.spectrum_of_isSameVertexReseminant_pos` prove the true multiplicity
    `n` and full ordered spectrum of $\tilde{R}_n$ (and all graphs in $\tilde{\mathcal{R}}$ of
    order $n + 5$) for $n > 0$.

## Source & Attribution

- **Title**: *The Adjacency Spectra of Some Families of Minimally Connected Prime Graphs*
- **Author(s)**: Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, Dawei Shen
- **Copyright**: Copyright © 2020 Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, Dawei Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08938 (`arXiv:2011.08938`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and diagram-witnessed
constructions in the compiled paper `Adjacency_Spectra_Paper.tex`
(Sections 1–4, ending at `\end{document}` at line 1342) are formalized completely with zero `sorry`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported
external megatheorems and zero open-conjecture axioms.

Two minor compiled statement discrepancies in the source preprint are formally disproved under
standard Lean axioms and repaired in [Formalization Notes](#formalization-notes):
1. `Adjacency_Spectra_Paper.tex:649-658`: the displayed $8 \times 8$ matrix for $A(S(4,3))$
   omits the bridge `1`s at 1-based positions `(4,5)` and `(5,4)` (making it singular, $\det = 0$,
   whereas $\det A(S(4,3)) = -19$).
2. `Adjacency_Spectra_Paper.tex:1195`: the spectrum table for $\tilde{R}_n$ ($n > 0$) prints the
   multiplicity of `-1` as `n - 5` instead of `n` (with matching proof slips at lines 1158 and
   1210), conflating $\lvert V(\tilde{R}_n)\rvert = n + 5$ with $n$.

## Module Map

- [`Papers/arxiv_2011_08938.lean`](Papers/arxiv_2011_08938/): Root export module re-exporting all
  seven formalization modules inside `namespace Papers.arxiv_2011_08938`.
- [`Graphs.lean`](Papers/arxiv_2011_08938/Graphs.lean): Admissible pairs `IsMinimallyConnectedBridgePair`, complete bridge
  graphs `completeBridgeGraph`, suspension vectors/graphs `suspensionVec` and `suspensionGraph`,
  vertex duplication `duplicateVertex` and `duplicateVertexFin`, reseminant families `ReseminantSeq`,
  `sameVertexSeq`, `IsReseminant`, `IsSameVertexReseminant`, `tildeRGraph`, $5$-cycle clique
  blowups `c5Blowup`, and Figure 1 witnesses.
- [`Determinants.lean`](Papers/arxiv_2011_08938/Determinants.lean): Determinants of $A(B_{m,n})$ and $A(\overline{B_{m,n}})$,
  closed-form inverse `completeBridgeInv`, determinant of $A(S(m,n))$, and Section 2 concrete
  examples (`B_{4,3}`, `S(4,3)`, and the printed $8 \times 8$ matrix disproof).
- [`BridgeEigenvalues.lean`](Papers/arxiv_2011_08938/BridgeEigenvalues.lean): Positive Perron–Frobenius theorem,
  rank-nullity multiplicity formula, `-1` multiplicity and non-`-1` invariants of $B_{m,n}$,
  $\lambda_1$ bounds, characteristic polynomial factor `bridgeCubicPoly`, and full ordered spectrum
  of $B_{m,m-1}$ ($m > 2$).
- [`ReseminantNegOne.lean`](Papers/arxiv_2011_08938/ReseminantNegOne.lean): Invariance of $\mathrm{rank}(I + A(G)) = 5$
  under vertex duplication, `-1` multiplicity $\lvert V(G)\rvert - 5$ for reseminant graphs, and
  $5$-cycle clique-blowup characterization of $\mathcal{R}$ and $\tilde{\mathcal{R}}$.
- [`ReseminantStructure.lean`](Papers/arxiv_2011_08938/ReseminantStructure.lean): Maximal $K^-_n$ induced subgraphs,
  structural characterizations of $\tilde{\mathcal{R}}$, uniqueness of $\tilde{R}_n$ up to
  isomorphism, isomorphism $\tilde{R}_n \cong S(n+2, 2)$, $\det A(\tilde{R}_n)$, and Figure 2
  witness.
- [`ReseminantEigenvalues.lean`](Papers/arxiv_2011_08938/ReseminantEigenvalues.lean): Vertex degrees, edge count, and
  $\lambda_1$ bounds for $\tilde{R}_n$, golden ratio eigenvalues $-\varphi$ and $\varphi^{-1}$,
  and characteristic polynomial of $\tilde{R}_n$.
- [`ReseminantSpectrum.lean`](Papers/arxiv_2011_08938/ReseminantSpectrum.lean): Bounds on $\theta_2 + \theta_3$ and
  $\theta_2 \theta_3$, full ordered spectra of $\tilde{R}_0$ and $\tilde{R}_n$ ($n > 0$), and
  disproof of the printed `-1` multiplicity `n - 5`.

## Fidelity Table

All Lean identifiers below live in `namespace Papers.arxiv_2011_08938`.

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1 `B_{m,n}` admissibility (`Adjacency_Spectra_Paper.tex:227`) | `IsMinimallyConnectedBridgePair`, `completeBridgeGraph`, `connected_completeBridgeGraph` | Source defines $B_{m,n}$ for $m \ge n > 1$, $(2,1)$, or $(1,1)$; Lean defines `IsMinimallyConnectedBridgePair m n` for those exact three cases and constructs `completeBridgeGraph m n hm hn` for any `1 ≤ m`, `1 ≤ n` | Connectedness and exact degree, max-degree, and edge-count formulas match; bridge connects `.inl ⟨m - 1, _⟩` and `.inr ⟨0, _⟩` | `SimpleGraph`, `PaperLib`'s `bridgeJoin ⊤ ⊤`, `Fin m ⊕ Fin n` | `1 ≤ m` and `1 ≤ n` prevent empty/out-of-bounds bridge indices; `completeBridgeGraph_four_three_connected` checks `B_{4,3}` | GENERALIZES |
| Sec. 1 Vertex duplication, `\mathcal{R}`, `\tilde{\mathcal{R}}` (`Adjacency_Spectra_Paper.tex:227,293`) | `duplicateVertex`, `duplicateVertexFin`, `ReseminantSeq`, `sameVertexSeq`, `IsReseminant`, `IsSameVertexReseminant` | Source starts from $C_5$ and iterates vertex duplication (or duplicating one fixed vertex of $C_5$); Lean formalizes universe-polymorphic predicates on any `SimpleGraph V` up to `≃g` | Closure under duplication and graph isomorphism proved; `IsSameVertexReseminant.isReseminant` embeds `\tilde{\mathcal{R}} ⊆ \mathcal{R}` | `SimpleGraph.cycleGraph 5`, `SimpleGraph.Iso` (`≃g`), `Option V`, `Fin (k + 5)` | Base `cycleGraph 5` and non-vacuous examples (`tildeRGraph`, `figureTwoGraph`) satisfy both predicates | FAITHFUL |
| Sec. 1 `S(m,n)` (`Adjacency_Spectra_Paper.tex:229`) | `suspensionVec`, `suspensionGraph`, `connected_suspensionGraph` | Source adjoins a vertex connected to every non-bridge vertex of $B_{m,n}$; Lean takes `1 ≤ m`, `1 ≤ n` (and `2 ≤ m ∨ 2 ≤ n` for connectedness) | Suspension vertex `.inr ()` has no self-loop and connects to all `x ≠ .inl ⟨m - 1, _⟩`, `x ≠ .inr ⟨0, _⟩`; connected for `2 ≤ m ∨ 2 ≤ n` | `completeBridgeGraph`, `Sum` with `Unit` | Guards `1 ≤ m`, `1 ≤ n` match `completeBridgeGraph`; excludes `(1,1)` where `S(1,1)` has an isolated vertex | FAITHFUL |
| Fig. 1  (`Adjacency_Spectra_Paper.tex:231-291`) | `completeBridgeGraph_four_three_connected`, `suspensionGraph_four_three_connected`, `tildeRGraph_one_edgeFinset_card`, `isMinimallyConnectedBridgePair_four_three` | Concrete parameter witnesses `(4,3)` for $B_{4,3}$ and $S(4,3)$, and `n = 1` for $\tilde{R}_1$ | Verifies $B_{4,3}$ and $S(4,3)$ are connected and $\tilde{R}_1$ has `6` vertices and `8` edges matching the TikZ edge list | `completeBridgeGraph`, `suspensionGraph`, `tildeRGraph`, `SimpleGraph.edgeFinset` | Jointly inhabits all standing parameters and confirms concrete edge count matching Fig. 1(iii) | FAITHFUL |
| Sec. 2 Eq.  (`Adjacency_Spectra_Paper.tex:300-318`) | `completeBridgeGraph_adj_inl_inl`, `completeBridgeGraph_adj_inr_inr`, `completeBridgeGraph_adj_inl_inr`, `completeBridgeGraph_adj_inr_inl`, `adjMatrix_suspensionGraph_fromBlocks` | Arbitrary `1 ≤ m`, `1 ≤ n` over `[Semiring R]` / `[CommRing R]` | Exact block adjacency entry formulas for $A(B_{m,n})$ and `Matrix.fromBlocks` decomposition of $A(S(m,n))$ | `SimpleGraph.adjMatrix`, `Matrix.fromBlocks`, `Matrix.replicateCol`, `Matrix.replicateRow` | Reindexing matches 1-based bridge vertices `(m, m+1)` to 0-based `(.inl ⟨m-1⟩, .inr ⟨0⟩)` | FAITHFUL |
| Sec. 2 Thm  (`Adjacency_Spectra_Paper.tex:322-328`) | `det_adjMatrix_completeBridgeGraph` | Source assumes admissible $B_{m,n}$ over $\mathbb{R}$; Lean assumes only `1 ≤ m`, `1 ≤ n`, and arbitrary `(R : Type*) [CommRing R]` | Concludes `((completeBridgeGraph m n hm hn).adjMatrix R).det = (-1) ^ (m + n - 1) * (3 - (m + n))` | `SimpleGraph.adjMatrix`, `Matrix.det`, `charpoly_adjMatrix_completeBridgeGraph` | Exponent `m + n - 1` guarded by `1 ≤ m`, `1 ≤ n` so `m + n ≥ 2`; non-vacuous at `B_{4,3}`, `B_{2,2}` | GENERALIZES |
| Sec. 2 Cor (`Adjacency_Spectra_Paper.tex:399-401`) | `det_adjMatrix_completeBridgeGraph_int_eq_iff`, `det_adjMatrix_completeBridgeGraph_eq_iff` | Source compares admissible pairs `(m,n)` and `(m',n')`; Lean takes any `1 ≤ m, n, m', n'` over `ℤ` and `ℝ` | Equivalence `det A(B_{m,n}) = det A(B_{m',n'}) ↔ m + n = m' + n'` | `det_adjMatrix_completeBridgeGraph` | Guard `2 ≤ m + n` avoids sign degeneracy; works directly over `ℤ` and `ℝ` | GENERALIZES |
| Sec. 2 Thm (`Adjacency_Spectra_Paper.tex:410-412`) | `det_adjMatrix_compl_completeBridgeGraph_of_ne_four`, `det_adjMatrix_compl_completeBridgeGraph_two_two`, `completeBridgeGraphTwoTwoIsoCompl` | Source assumes admissible $B_{m,n}$ and splits $m+n \ne 4$ vs $B_{2,2}$; Lean takes any `1 ≤ m`, `1 ≤ n` and arbitrary `(R : Type*) [CommRing R]` | Determinant of $A(\overline{B_{m,n}})$ is `0` when `m + n ≠ 4` and `1` for $B_{2,2}$ via `B_{2,2} ≃g (B_{2,2})ᶜ` | `SimpleGraph.compl` (`Gᶜ`), `SimpleGraph.adjMatrix`, `Matrix.det` | `completeBridgeGraphTwoTwoIsoCompl` witnesses self-complementarity of $B_{2,2}$ on `Fin 2 ⊕ Fin 2` | GENERALIZES |
| Sec. 2 Lemma  (`Adjacency_Spectra_Paper.tex:445-455`) | `completeBridgeInv`, `adjMatrix_completeBridgeGraph_mul_completeBridgeInv`, `inv_adjMatrix_completeBridgeGraph_eq`, `adjMatrix_completeBridgeGraph_inv_apply_{diag,same_side,cross_side}`, `adjMatrix_completeBridgeGraph_reindex_inv_apply_{diag,same_side,cross_side}` | Source considers invertible $A(B_{m,n})$ over $\mathbb{R}$; Lean takes `1 ≤ m`, `1 ≤ n`, any `(R : Type*) [Field R]` with `((m : R) + n - 3) ≠ 0`, plus `*_real` lemmas assuming `m + n ≠ 3` | Exact formulas `-(m+n-4)/(m+n-3)` (diagonal non-bridge), `1/(m+n-3)` (same side non-bridge), and `-1/(m+n-3)` (cross side non-bridge) on both `Fin m ⊕ Fin n` and `Fin (m + n)` | `Matrix`, `finSumFinEquiv`, `Matrix.reindex` | Division by `m + n - 3` explicitly guarded by `hmn ≠ 0`; all `49` entries verified for `B_{4,3}` | GENERALIZES |
| Sec. 2 Thm  (`Adjacency_Spectra_Paper.tex:582-588`) | `det_adjMatrix_suspensionGraph` | Source assumes $S(m,n)$ from admissible $B_{m,n}$ over $\mathbb{R}$; Lean takes arbitrary `1 ≤ m`, `1 ≤ n` and `(R : Type*) [CommRing R]` | Proves `det A(S(m,n)) = (-1) ^ (m + n) * (4 * m * n - 5 * (m + n) + 6)` (checking `m+n = 3` directly and using Schur complement over `ℚ` otherwise) | `suspensionGraph`, `PaperLib`'s `SchurComplement`, `Matrix.det` | Uniformly covers `(2,1)` and `(1,2)` where $A(B_{m,n})$ is singular; `m, n : ℕ` cast cleanly to `R` | GENERALIZES |
| Sec. 2 Examples $B_{4,3}, S(4,3)$ (`Adjacency_Spectra_Paper.tex:646-683`) | `det_adjMatrix_suspensionGraph_four_three`, `printedBridgeFourThreeInvMatrix`, `reindex_inv_adjMatrix_completeBridgeGraph_four_three`, `adjMatrix_completeBridgeGraph_four_three_inv_apply`, `printedSuspensionFourThreeMatrix`, `det_printedSuspensionFourThreeMatrix_eq_zero`, `printedSuspensionFourThreeMatrix_det_ne_adjMatrix_suspensionGraph`, `printedSuspensionFourThreeMatrix_eq_ite_adjMatrix_suspensionGraph` | Concrete $B_{4,3}$ and $S(4,3)$ matrices and inverse | Confirms all `49` entries of $A(B_{4,3})^{-1}$ and $\det A(S(4,3)) = -19$; disproves the printed $8 \times 8$ matrix for $A(S(4,3))$ (`det = 0 ≠ -19`, agreeing except at `(3,4)` and `(4,3)`) | `Matrix.of`, `finSumFinEquiv`, `Matrix.reindex`, `suspensionGraph`, `completeBridgeGraph` | Exact 0-based vs 1-based correspondence (`(3,4), (4,3)` $\leftrightarrow$ `(4,5), (5,4)`) checked entrywise | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Sec. 3 Lemma  (`Adjacency_Spectra_Paper.tex:690-693`) | `perron_frobenius_pos` | Source takes `[Nonempty V]`, `A : Matrix V V ℝ`, entrywise `0 < A i j`; Lean matches all binders identically | Exists `λ₁ > 0` of algebraic multiplicity `1` with `\Vert μ \Vert < λ₁` for every other `μ ∈ spectrum ℂ` and `\lvert r \rvert < λ₁` for `r ≠ λ₁` in `spectrum ℝ` | `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.{Irreducible,Primitive}`, `spectrum` | Strict positivity `∀ i j, 0 < A i j` avoids zero-matrix Perron degeneracies; non-vacuous on positive `1 × 1` / `J` matrices | FAITHFUL |
| Sec. 3 Lemma  (`Adjacency_Spectra_Paper.tex:695-698`) | `eigenvalueMultiplicity_eq_card_sub_rank` | Source takes finite graph $\Gamma$ on $n$ vertices and $\lambda \in \mathbb{R}$; Lean takes finite `SimpleGraph V`, `[DecidableRel G.Adj]`, `lam : ℝ` | `G.eigenvalueMultiplicity lam = Fintype.card V - (lam • 1 - G.adjMatrix ℝ).rank` | `SimpleGraph.eigenvalueMultiplicity`, `Matrix.rank`, `LinearMap.finrank_range_add_finrank_ker` | Uses geometric = algebraic multiplicity for symmetric real adjacency matrices via `finrank_eigenspace_eq_eigenvalueMultiplicity` | FAITHFUL |
| Sec. 3 Lemma  (`Adjacency_Spectra_Paper.tex:702-705`) | `eigenvalueMultiplicity_completeBridgeGraph_neg_one`, `eigenvalueMultiplicity_completeBridgeGraph_neg_one_of_pair`, `rank_one_add_adjMatrix_completeBridgeGraph` | Source assumes admissible pair with $m + n > 4$; Lean proves both the exact pair theorem (`hpair` + `h4 : 4 < m + n`) and general `2 ≤ m`, `2 ≤ n` | `-1` has multiplicity `m + n - 4` and `rank (1 + A(B_{m,n})) = 4` | `completeBridgeGraph`, `SimpleGraph.eigenvalueMultiplicity`, `Matrix.rank` | Guard `2 ≤ m, 2 ≤ n` guarantees `4 ≤ m + n` and matches `m + n > 4` for admissible pairs; checked on `B_{3,2}` | GENERALIZES |
| Sec. 3 Non-`-1` eigenvalue invariants (`Adjacency_Spectra_Paper.tex:736-739`) | `sum_spectrumMultiset_sub_neg_one_completeBridgeGraph`, `prod_spectrumMultiset_sub_neg_one_completeBridgeGraph`, `prod_sub_sum_spectrumMultiset_sub_neg_one_completeBridgeGraph` | Source assumes admissible $B_{m,n}$ with $m + n > 4$; Lean assumes `2 ≤ m`, `2 ≤ n` | Removing `m + n - 4` copies of `-1` from `spectrumMultiset` gives sum `m + n - 4`, product `m + n - 3`, and `∏ λ^*_i - ∑ λ^*_i = 1` | `SimpleGraph.spectrumMultiset`, `Multiset.replicate` | Multiset subtraction matches the exact `m + n - 4` copies of `-1`; casts to `ℝ` guarded by `2 ≤ m, 2 ≤ n` | GENERALIZES |
| Sec. 3 Lemma  (`Adjacency_Spectra_Paper.tex:742-752`) | `adjEigenvalues_zero_completeBridgeGraph_bounds`, `adjEigenvalues_zero_completeBridgeGraph_eq_bounds` | Source assumes `m ≥ n` and $B_{m,n}$; Lean assumes `1 ≤ m`, `1 ≤ n`, `n ≤ m` (and `m = n`, `1 ≤ m` for the tightened bound) | `m - 1 ≤ λ₁ ≤ m` in general, and `m - (1 - 1 / m) ≤ λ₁ ≤ m` when `m = n` | `SimpleGraph.adjEigenvalues`, `PaperLib`'s `adjSpectralRadius`, `avgDegree_le_adjSpectralRadius`, `adjSpectralRadius_le_maxDegree` | 0-indexed `adjEigenvalues 0` matches 1-based greatest eigenvalue `λ₁`; `1 ≤ m` guards division `1 / m` | FAITHFUL |
| Sec. 3 Lemma  (`Adjacency_Spectra_Paper.tex:767-769`) | `adjEigenvalues_one_completeBridgeGraph_pred` | Source assumes `m > 2`; Lean assumes `hm : 2 < m` | `G.adjEigenvalues ⟨1, _⟩ = m - 2` for `B_{m, m-1}` | `completeBridgeGraph`, `SimpleGraph.adjEigenvalues`, `spectrum_completeBridgeGraph_pred` | 0-indexed `⟨1, _⟩` is second largest eigenvalue `λ₂`; `2 < m` ensures `1 ≤ m - 1` and `m - 2 > 0`; checked on `B_{3,2}` | FAITHFUL |
| Sec. 3 Cor  (`Adjacency_Spectra_Paper.tex:788-794`) | `bounds_lambda_three_four_completeBridgeGraph_pred` | Source assumes `m > 2`; Lean assumes `hm : 2 < m` | Non-`-1` eigenvalues `λ^*_3` (`adjEigenvalues 2`) and `λ^*_4` (`adjEigenvalues (2*m-2)`) satisfy `-3 ≤ λ^*_3 + λ^*_4 ≤ -2` and `2 / m ≤ λ^*_3 * λ^*_4 ≤ 2 / (m - 1)` | `completeBridgeGraph`, `SimpleGraph.adjEigenvalues`, `bridgeCubicPoly` | Indices `2` and `2 * m - 2` are valid in `Fin (2 * m - 1)` for `m > 2` and match `-1 < λ^*_3 < 0` and `λ^*_4 < -1` | FAITHFUL |
| Sec. 3 Thm  (`Adjacency_Spectra_Paper.tex:802-808`) | `bridgeCubicPoly`, `charpoly_adjMatrix_completeBridgeGraph_pred` | Source assumes `m > 2` over $\mathbb{R}$; Lean takes `hm : 2 < m` and any `(R : Type*) [CommRing R]` | `χ(A(B_{m, m-1})) = bridgeCubicPoly m R * (X - (m - 2)) * (X + 1) ^ (2 * m - 5)` | `Matrix.charpoly`, `Polynomial`, `bridgeCubicPoly` | Exponent `2 * m - 5 ≥ 1` since `m > 2`; concrete checks on `B_{3,2}` and `B_{4,3}` | GENERALIZES |
| Sec. 3 Thm Ordered spectrum of $B_{m,m-1}$ (`Adjacency_Spectra_Paper.tex:837-845`) | `exists_roots_bridgeCubicPoly`, `spectrum_completeBridgeGraph_pred` | Source assumes `m > 2`; Lean assumes `hm : 2 < m` | Exists cubic roots `θ₁ > m - 2 > 0 > θ₂ > -1 > θ₃`, exact `spectrumMultiset`, multiplicities `1, 1, 1, 2m-5, 1`, and full `adjEigenvalues` ordering | `bridgeCubicPoly`, `SimpleGraph.spectrumMultiset`, `SimpleGraph.eigenvalueMultiplicity`, `SimpleGraph.adjEigenvalues` | Uses IVT for exact root isolation without gaps; `m > 2` guarantees `2 * m - 5 ≥ 1` and `m - 2 > 0` | FAITHFUL |
| Sec. 4 Lemma  (`Adjacency_Spectra_Paper.tex:857-860`) | `notMem_spectrumMultiset_cycleGraph_five_neg_one`, `eigenvalueMultiplicity_cycleGraph_five_neg_one`, `rank_one_add_adjMatrix_duplicateVertex`, `rank_one_add_adjMatrix_of_isReseminant`, `eigenvalueMultiplicity_neg_one_of_isReseminant`, `neg_one_mem_spectrumMultiset_of_isReseminant` | Source assumes $\Gamma \in \mathcal{R}$ and splits $\lvert V(\Gamma)\rvert > 5$ vs $\Gamma = C_5$; Lean takes finite `SimpleGraph V`, `[DecidableRel G.Adj]`, `IsReseminant G` (plus `5 < Fintype.card V` for membership) | `-1` is not an eigenvalue of $C_5$, vertex duplication preserves `rank (I + A(G)) = 5`, and every finite reseminant graph has `-1` multiplicity `Fintype.card V - 5` | `IsReseminant`, `duplicateVertex`, `cycleGraph 5`, `Matrix.rank`, `eigenvalueMultiplicity_eq_card_sub_rank` | `Fintype.card V - 5 = 0` when `V ≃ Fin 5`; non-vacuous at `C_5`, `tildeRGraph n`, and `figureTwoGraph` | FAITHFUL |
| Sec. 4 Def Maximal $K^-_n$ (`Adjacency_Spectra_Paper.tex:884-887`) | `IsAlmostComplete`, `isAlmostComplete_iff`, `IsMaximalAlmostComplete`, `isMaximalAlmostComplete_iff`, `iso_isAlmostComplete_iff`, `iso_isMaximalAlmostComplete_iff` | Source defines induced subgraph $\Gamma[\pi] \cong K^-_n$ maximal wrt adjoining any $v \notin \pi$; Lean defines on any `SimpleGraph V` and `S : Finset V` | Exact predicate for unique missing edge in `S` and no superset `insert v S` (`v ∉ S`) having this property, plus isomorphism transport | `Finset`, `Sym2`, `SimpleGraph`, `SimpleGraph.Iso` | Faithful 1:1 translation of induced `K^-_n` and maximality | FAITHFUL |
| Sec. 4 Lemma  & Fig. 2 (`Adjacency_Spectra_Paper.tex:892-895,897-929`) | `isSameVertexReseminant_iff_subsingleton_maximalAlmostComplete`, `figureTwoGraph`, `isReseminant_figureTwoGraph`, `not_isSameVertexReseminant_figureTwoGraph` | Source assumes `IsReseminant G`; Lean assumes `[DecidableEq V]`, `{G : SimpleGraph V}`, `hG : IsReseminant G` | `IsSameVertexReseminant G ↔ Set.Subsingleton {S : Finset V \mid 4 ≤ S.card ∧ IsMaximalAlmostComplete G S}`; concrete 7-vertex `figureTwoGraph` lies in `\mathcal{R} \setminus \tilde{\mathcal{R}}` | `IsReseminant`, `IsSameVertexReseminant`, `IsMaximalAlmostComplete`, `c5Blowup`, `duplicateVertexFin` | Uses `c5Blowup` representation from `ReseminantNegOne`; `figureTwoGraph` matches Figure 2 (`duplicateVertexFin (duplicateVertexFin (cycleGraph 5) 1) 2`) | FAITHFUL |
| Sec. 4 Cor  (`Adjacency_Spectra_Paper.tex:953-956`) | `isSameVertexReseminant_iff_exists_adj_degree_two` | Source assumes `IsReseminant G`; Lean assumes `[Fintype V]`, `[DecidableRel G.Adj]`, `hG : IsReseminant G` | `IsSameVertexReseminant G ↔ ∃ u v : V, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2` | `IsReseminant`, `IsSameVertexReseminant`, `SimpleGraph.degree`, `c5Blowup` | Proved via `c5Blowup` degree characterization without gaps | FAITHFUL |
| Sec. 4 Lemma Uniqueness in `\tilde{\mathcal{R}}` (`Adjacency_Spectra_Paper.tex:964-966`) | `exists_isSameVertexReseminant_fin`, `nonempty_iso_of_isSameVertexReseminant`, `nonempty_iso_tildeRGraph_of_isSameVertexReseminant` | Source assumes $n \ge 5$; Lean separates existence (`5 ≤ n`) and isomorphism uniqueness (`Fintype.card V = Fintype.card W`, and `Fintype.card V = n + 5`) | For each order `n ≥ 5`, there exists a graph in `\tilde{\mathcal{R}}`, and any two of equal finite cardinality are isomorphic (to `tildeRGraph (n - 5)`) | `IsSameVertexReseminant`, `tildeRGraph`, `c5Blowup` | Cyclic rotation `c5BlowupRotateIso` resolves choice of duplicated base vertex in $C_5$ cleanly | FAITHFUL |
| Sec. 4 Def `\tilde{R}_n` & Fig. 3 (`Adjacency_Spectra_Paper.tex:973-976,978-1036`) | `tildeRGraph`, `tildeRGraph_zero`, `tildeRGraph_succ`, `isSameVertexReseminant_tildeRGraph`, `tildeRGraph_adj_iff` | Parameter `n : ℕ` (representing `n + 5` vertices) | Defines canonical `\tilde{R}_n` on `Fin (n + 5)` via duplicating vertex `0` `n` times, proves `\tilde{R}_n ∈ \tilde{\mathcal{R}}`, and gives explicit adjacency characterization | `sameVertexSeq`, `duplicateVertexFin`, `cycleGraph 5` | Index offset `n + 5` matches source definition exactly; checked at `n = 1` (`8` edges) | FAITHFUL |
| Sec. 4 Lemma  & Fig. 4 (`Adjacency_Spectra_Paper.tex:1041-1090`) | `tildeRGraphIsoSuspensionGraph`, `det_adjMatrix_tildeRGraph` | Source states $\tilde{R}_n \cong S(n+2, 2)$ (proof text at line 1047 has minor index typos); Lean proves for all `n : ℕ` | Explicit graph isomorphism `tildeRGraph n ≃g suspensionGraph (n + 2) 2 _ _`, yielding `det A(\tilde{R}_n) = (-1)^n * (3 * n + 2)` over any `[CommRing R]` | `tildeRGraph`, `suspensionGraph`, `det_adjMatrix_suspensionGraph` | Verified uniformly for `n = 0` ($C_5 \cong S(2,2)$) and all `n > 0`, including Fig. 4 (`n = 2`) | FAITHFUL |
| Sec. 4 Lemma  (`Adjacency_Spectra_Paper.tex:1094-1097`) | `degree_tildeRGraph`, `maxDegree_tildeRGraph`, `adjEigenvalues_zero_tildeRGraph_bounds`, `adjEigenvalues_zero_of_isSameVertexReseminant` | Parameter `n : ℕ` (and any `G` with `IsSameVertexReseminant G`, `Fintype.card V = n + 5`) | `((n : ℝ) + 1) * ((n : ℝ) + 4) / ((n : ℝ) + 3) ≤ λ₁ ≤ n + 2` | `tildeRGraph`, `SimpleGraph.adjEigenvalues`, `PaperLib`'s `adjSpectralRadius`, `avgDegree_le_adjSpectralRadius`, `adjSpectralRadius_le_maxDegree` | Denominator `n + 3 > 0` for all `n : ℕ`; proved via maximal $K^-_{n+3}$ induced subgraph average degree and `maxDegree = n + 2` | FAITHFUL |
| Sec. 4 Thm  (`Adjacency_Spectra_Paper.tex:1106-1109`) | `row_neg_goldenRatio_sub_adjMatrix_tildeRGraph`, `row_inv_goldenRatio_sub_adjMatrix_tildeRGraph`, `neg_goldenRatio_mem_spectrumMultiset_tildeRGraph`, `inv_goldenRatio_mem_spectrumMultiset_tildeRGraph`, `neg_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant`, `inv_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant` | All `n : ℕ` (and any finite `G` in `\tilde{\mathcal{R}}`) | Both `-Real.goldenRatio` and `Real.goldenRatio⁻¹` lie in `G.spectrumMultiset`, witnessed by explicit linear combinations of the four non-duplicated $C_5$ rows | `tildeRGraph`, `Real.goldenRatio`, `SimpleGraph.spectrumMultiset`, `Matrix.row` | Uses canonical `Mathlib`'s `Real.goldenRatio` (`Real.goldenRatio_sq`); works uniformly at `n = 0` and all `n : ℕ` | FAITHFUL |
| Sec. 4 Thm  (`Adjacency_Spectra_Paper.tex:1148-1155`) | `tildeRCubicPoly`, `card_edgeFinset_tildeRGraph`, `charpoly_adjMatrix_tildeRGraph`, `charpoly_adjMatrix_of_isSameVertexReseminant` | Source assumes `n : ℕ` over $\mathbb{R}$; Lean takes `n : ℕ` and arbitrary `(R : Type*) [CommRing R]` (plus any finite `G` in `\tilde{\mathcal{R}}` on `n + 5` vertices) | `χ(A(\tilde{R}_n)) = tildeRCubicPoly n R * (X + 1) ^ n * (X ^ 2 + X - 1)` | `tildeRCubicPoly`, `Matrix.charpoly`, `Polynomial`, `PaperLib`'s `JoinSpectrum` / `SchurComplement` (`det_fromBlocks_neg_vecMulVec`) | Proved via block Schur/rank-1 formula matching exact statement (proof slip `(x+1)^{n-5}` at line 1158 noted in `## Formalization Notes`) | GENERALIZES |
| Sec. 4 Lemma  (`Adjacency_Spectra_Paper.tex:1179-1185`) | `adjEigenvalues_zero_eq_largest_root_tildeRCubicPoly`, `bounds_theta_two_three_tildeRGraph`, `bounds_theta_two_three_tildeRGraph_pos` | Parameter `n : ℕ` (with `θ₁ ≥ θ₂, θ₃` largest cubic root, and `0 < n` for `adjEigenvalues 1` and `adjEigenvalues (n + 4)`) | `-1 ≤ θ₂ + θ₃ ≤ -(n + 1) / (n + 3)` and `-(2 + 3 * n) * (n + 3) / ((n + 1) * (n + 4)) ≤ θ₂ * θ₃ ≤ -(2 + 3 * n) / (n + 2)` | `tildeRCubicPoly`, `adjEigenvalues_zero_tildeRGraph_bounds`, `SimpleGraph.adjEigenvalues` | All denominators `(n+3)`, `(n+1)*(n+4)`, `(n+2)` strictly positive for `n : ℕ` | FAITHFUL |
| Sec. 4 Thm Ordered spectrum of `\tilde{R}_n` (`Adjacency_Spectra_Paper.tex:1192-1204`) | `spectrum_tildeRGraph_zero`, `exists_roots_tildeRCubicPoly`, `spectrum_tildeRGraph_pos`, `spectrum_of_isSameVertexReseminant_pos`, `eigenvalueMultiplicity_tildeRGraph_neg_one_ne_sub_five`, `tildeRGraph_printed_spec_mult_sum_ne`, `tildeRGraph_one_spectrum_witness` | Splits `n = 0` (`tildeRGraph 0 = C_5`) and `hn : 0 < n` | Exact spectrum of `\tilde{R}_0` (`1, 2, 2`); for `0 < n`, `θ₁ > θ₂ > φ⁻¹ > -1 > -φ > θ₃` with multiplicities `1, 1, 1, n, 1, 1`; disproves printed `-1` multiplicity `n - 5` | `tildeRCubicPoly`, `Real.goldenRatio`, `SimpleGraph.spectrumMultiset`, `SimpleGraph.eigenvalueMultiplicity`, `SimpleGraph.adjEigenvalues` | Disproof + sharp multiplicity `n` (summing to `n + 5`) checked universally for `0 < n` and concretely at `n = 1` | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
