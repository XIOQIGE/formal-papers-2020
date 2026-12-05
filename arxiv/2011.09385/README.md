# Spectral Properties of the Non-Backtracking Matrix of a Graph (`arXiv:2011.09385v1`)

Lean 4 formalization of Cory Glover and Mark Kempton, *Spectral properties of the non-backtracking matrix of a graph* (`arXiv:2011.09385v1`, `draft.tex`). All definitions, constructions, lemmas, propositions, theorems, corollaries, and non-vacuity witnesses live strictly inside `namespace Papers.arxiv_2011_09385` on canonical `Mathlib`, `TauCeti`, and `PaperLib` graph, matrix, spectral-radius, and eigenspace carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Spectral properties of the non-backtracking matrix of a graph*
- **Author(s)**: Cory Glover, Mark Kempton
- **Copyright**: Copyright © 2020 Cory Glover, Mark Kempton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09385 (`arXiv:2011.09385v1`, `draft.tex`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every compiled section, definition, construction, lemma, proposition, theorem, and corollary in `draft.tex` (`985` lines), including the Lubetzky–Peres unitary block decomposition quoted in Section 4 (Remark 2 / Theorem 4.1, `draft.tex:471-483`), is formalized with zero `sorry`s. Commented-out prose in `draft.tex` (such as `% \section{Conclusion}` at `draft.tex:974-978`) is outside the compiled paper. All three inline TikZ figures (Figures 1–3) illustrate structural graph constructions (`cycleGraph`, `wedgeSum`, `pinwheelGraph`) formalized in `Constructions.lean` and `Cycles.lean`.
- **Minor source discrepancies**: Seven minor statement discrepancies in `arXiv:2011.09385v1` (Theorem 3.2 exponent `2(n-1)`, Theorems 3.4 & 3.5 omitted imaginary unit `i`, Proposition 5.2(iv) isolated-vertex degree-`0` case, Proposition 5.3 omitted `xᵀ y` normalization denominator, Corollary 5.7.1 Hong–Shu–Fang / Das–Kumar bound constants, Theorem 2.2 omitted `2 ≤ d` requirement for `m - n` multiplicity, and Remark 7 omitted eigenvalue-separation condition `λ_i² ≠ 4(d - 1)` for diagonalizability of `K`) have explicit Lean counterexample theorems and sharp repaired theorems; all downstream claims are proved. See [Formalization Notes](#formalization-notes).
- **Standard `K₁` (`2 ≤ |V|`) boundary notes**: On the one-vertex graph `K₁` (`⊥ : SimpleGraph (Fin 1)`), the dart set is empty (making `B` an empty `0 × 0` matrix with `ρ(B) = 0`) and `G` has `d_max = 0` and `0` leaves, so `ρ(B) ≤ d_max - 1` (`0 > -1`) in Proposition 5.1, `-ρ(B) ∈ σ(B)` in Theorem 5.9(v), and `0 ∈ σ(K)` in Corollary 5.9.1 naturally require `[Nontrivial V]` (`2 ≤ |V|`). All three full statements are proved under `[Nontrivial V]`, alongside the explicit `K₁` boundary theorems `prop51_boundary_bot_fin_one` (`EigenvalueBounds.lean`), `neg_realSpectralRadius_notMem_spectrum_nonBacktracking_bot_fin_one`, and `zero_notMem_spectrum_iharaMatrix_bot_fin_one` (`Bipartite.lean`).

## Module Map

- **`Papers/arxiv_2011_09385/Defs.lean`** — Section 2 & Section 4 core matrices (`nonBacktrackingMatrix`, `dartAdjMatrix`, `dartRevMatrix`, `dartHeadMatrix`, `dartTailMatrix`, `iharaMatrix`), algebraic identities, and Ihara's Theorem (Theorem 2.1).
- **`Papers/arxiv_2011_09385/Constructions.lean`** — Directed cycle matrix (`directedCycleMatrix`), one-vertex graph amalgamation (`wedgeSum`, `wedgeSumDartEquiv`, `card_edgeFinset_wedgeSum`, `connected_wedgeSum`), and pinwheel graphs (`pinwheelGraph`).
- **`Papers/arxiv_2011_09385/RegularIrreducible.lean`** — Regular graph non-backtracking spectrum with `2 ≤ d` hypothesis and `K₂` counterexample (Theorem 2.2), cycle-vs-irreducibility criterion for `B` (Proposition 2.3), and `K`-diagonalizability under `λ_i² ≠ 4(d - 1)` with `C₃` counterexample plus unconditional `d ≥ 2` spectrum correspondence (Remark 7, `draft.tex:648-682`).
- **`Papers/arxiv_2011_09385/Trees.lean`** — Directed rooted tree spectrum (Lemma 3.1), tree non-backtracking spectrum with `2(n-1)` exponent repair and `K₂` counterexample (Theorem 3.2), pendant-tree attachments (Corollary 3.2.1), and `G.deletePendants` invariance.
- **`Papers/arxiv_2011_09385/Cycles.lean`** — Directed cycle spectrum (Lemma 3.3), undirected cycles with complex unit-root repair and counterexamples (Theorem 3.4), pendant-cycle attachments with complex unit-root repair and counterexample (Theorem 3.5, Fig. 2), and pinwheel graph characteristic polynomial, multiplicities, irreducibility, and spectral radius (Corollary 3.5.1, Fig. 3).
- **`Papers/arxiv_2011_09385/BlockDecomposition.lean`** — Lubetzky–Peres reversal-eigenspace and incidence nullspace dimensions (`draft.tex:515-517`), almost-similarity block decomposition (Theorem 4.2, with `m ≥ n` on `exists_almostSimilarity_matrix`) and eigenvector correspondence (Remark 4), and properties of `K` (Proposition 5.2(i)–(iv)) with isolated-vertex counterexamples and sharp invertibility characterization (`IsUnit (iharaMatrix G 𝔽) ↔ ∀ v, G.degree v ≠ 1`).
- **`Papers/arxiv_2011_09385/RegularDecompositionBase.lean`** — Lubetzky–Peres block matrix API (`lubetzkyPeresBlockMatrix`), regular cardinality identities, unitary conjugation bridge, head/tail dart lifts (`headVec`, `tailVec`), and adjacency eigenbasis bounds.
- **`Papers/arxiv_2011_09385/RegularDecomposition.lean`** — Unitary upper-triangular block decomposition of `B` for connected `d`-regular graphs with `d ≥ 3` (Section 4, Remark 2 / Theorem 4.1, Lubetzky–Peres, `draft.tex:471-483`), proved under standard Lean axioms (`exists_unitary_blockDiagonal_nonBacktrackingMatrix`, `exists_unitary_blockDiagonal_nonBacktrackingMatrix_half`).
- **`Papers/arxiv_2011_09385/EigenvalueBounds.lean`** — Spectral-radius upper bound `ρ(B) ≤ d_max - 1` and regularity equality criterion with `K₁` boundary theorem `prop51_boundary_bot_fin_one` (Proposition 5.1), quadratic eigenvalue formula with normalization repair and `K₃` counterexample (Proposition 5.3), and lower modulus bound `1 ≤ ‖μ‖` for non-tree graphs without degree-`1` vertices (Theorem 5.4).
- **`Papers/arxiv_2011_09385/SpectralRadiusBounds.lean`** — Strict lower bound `1 < ρ(K) = ρ(B)` for connected graphs with at least `n` edges (Proposition 5.5), positivity of the `K`-Perron eigenvector `y` (Lemma 5.6), Perron upper bound on `ρ(B)` via `ρ(A)` (Theorem 5.7), and Hong–Shu–Fang / Das–Kumar edge-vertex bound with `K₃`/`K₅` counterexamples and sharp repair (Corollary 5.7.1).
- **`Papers/arxiv_2011_09385/BipartiteAdjacency.lean`** — Adjacency-matrix bipartiteness characterization (Theorem 5.8), core pruning characteristic polynomial reduction, and Perron spectral-radius membership in `spectrum ℂ` for `B` and `K`.
- **`Papers/arxiv_2011_09385/Bipartite.lean`** — Tree spectrum and `0`-multiplicity lower bound for `K` (Corollary 5.9.1), six-item bipartiteness equivalence for `σ(B)` and `σ(K)` (Theorem 5.9), `K₁` boundary notes, and intended-domain non-vacuity witnesses (`diamondGraph_witness`, `completeBipartiteGraph_two_three_witness`, `starThree_tree_witness`, `completeGraph_four_lubetzkyPeres_witness`).

## Formalization Notes

This section records seven minor, repairable statement discrepancies observed while formalizing Cory Glover and Mark Kempton, *Spectral properties of the non-backtracking matrix of a graph* (`arXiv:2011.09385v1`, `draft.tex`). In every case, the compiled source statement is disproved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit counterexamples, and both the sharp repaired theorem and all downstream results are proved under standard Lean axioms.

---

### 1. Theorem 3.2 (`draft.tex:250`) — Tree Characteristic Polynomial Exponent

- **Source location**: `draft.tex:248-252` (`arXiv:2011.09385v1`).
- **Compiled statement**:
  > *"Let $B$ be the non-backtracking matrix of a tree $G$. Then $\text{det}(\lambda I-B)=\lambda^{2n-1}$."*
- **Discrepancy**: On an $n$-vertex tree $G$, there are $n - 1$ undirected edges and therefore $2(n - 1)$ directed edges (darts), so $B$ is a $2(n-1) \times 2(n-1)$ matrix and its characteristic polynomial has degree $2(n-1)$ rather than $2n-1$. The proof in the source (`draft.tex:267`) correctly concludes $\det(\lambda I - B) = \lambda^{2(n-1)}$.
- **Counterexample**: $K_2$ (`completeGraph (Fin 2)`), a tree on $n = 2$ vertices with $2 \times 2$ non-backtracking matrix $B = 0$. Its actual characteristic polynomial is $\lambda^2$, whereas $\lambda^{2n-1} = \lambda^3$ (e.g. $\det(2I - B) = 4 \neq 8$).
- **Lean 4 disproofs** (`Papers/arxiv_2011_09385/Trees.lean`):
  - `Papers.arxiv_2011_09385.erratum_charpoly_nonBacktrackingMatrix_completeGraph_two`
  - `Papers.arxiv_2011_09385.erratum_det_nonBacktrackingMatrix_completeGraph_two`
- **Sharp repair** (`Papers/arxiv_2011_09385/Trees.lean`):
  - `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_of_isTree`: `(nonBacktrackingMatrix G R).charpoly = Polynomial.X ^ (2 * (Fintype.card V - 1))`
  - `Papers.arxiv_2011_09385.det_smul_one_sub_nonBacktrackingMatrix_of_isTree`
  - `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_of_isTree`
  - Downstream Corollary 3.2.1 is proved faithfully with exponent $2(n-1)$ in `charpoly_nonBacktrackingMatrix_wedgeSum_isTree` and `rootMultiplicity_zero_charpoly_nonBacktrackingMatrix_wedgeSum_isTree`.

---

### 2. Theorems 3.4 & 3.5 (`draft.tex:302-305`, `draft.tex:350-353`) — Missing Imaginary Unit in Cycle Eigenvalues

- **Source location**: `draft.tex:303` (Theorem 3.4) and `draft.tex:352` (Theorem 3.5), `arXiv:2011.09385v1`.
- **Compiled statements**:
  - Theorem 3.4 (`draft.tex:303`): *"Then the eigenvalues of $B$ are $e^{2\pi j/n}$ for $j=0,...,n-1$ and each eigenvalue has multiplicity 2."*
  - Theorem 3.5 (`draft.tex:352`): *"Then $e^{2\pi j/n}\in\sigma(B)$ for $j=0,...,n-1$."*
- **Discrepancy**: Both statements omit the imaginary unit $i$ in the exponent (whereas the proof of Theorem 3.5 at `draft.tex:364-365` uses $e^{2\pi i j / n}$). For $j \ge 1$, the real number $\exp(2\pi j/n) > 1$ exceeds the spectral radius of $B(C_n)$ (which is $1$) and, for $K_3 \vee C_3$, satisfies $\exp(2\pi/3) > 7.29 > 3$, lying outside all Gershgorin disks of $B$.
- **Counterexamples**:
  - $C_n$ (`cycleGraph n`) for any $n \ge 3$ and $j \ge 1$, in particular $C_3$ at $j = 1$: $\exp(2\pi/3) \notin \sigma(B(C_3))$.
  - $K_3$ joined at one vertex to $C_3$ (`wedgeSum (completeGraph (Fin 3)) (cycleGraph 3) 0 0`) at $j = 1$: $\exp(2\pi/3) \notin \sigma(B)$.
- **Lean 4 disproofs** (`Papers/arxiv_2011_09385/Cycles.lean`):
  - `Papers.arxiv_2011_09385.erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph`
  - `Papers.arxiv_2011_09385.erratum_mem_spectrum_nonBacktrackingMatrix_cycleGraph_three`
  - `Papers.arxiv_2011_09385.erratum_mem_spectrum_nonBacktrackingMatrix_wedgeSum_K3_C3`
- **Sharp repairs** (`Papers/arxiv_2011_09385/Cycles.lean`):
  - `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_cycleGraph`, `Papers.arxiv_2011_09385.rootMultiplicity_charpoly_nonBacktrackingMatrix_cycleGraph`, and `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_cycleGraph_complex` (eigenvalues $e^{2\pi i j/n}$ with multiplicity $2$)
  - `Papers.arxiv_2011_09385.exp_mem_spectrum_nonBacktrackingMatrix_wedgeSum_cycleGraph` ($e^{2\pi i j/n} \in \sigma(B)$)

---

### 3. Proposition 5.2(iv) (`draft.tex:578`) — Invertibility of $K$ with Isolated Vertices

- **Source location**: `draft.tex:572-580` (`arXiv:2011.09385v1`).
- **Compiled statement**:
  > *"(iv) $K$ is invertible with inverse $K^{-1}=\begin{bmatrix}0&-I\\(D-I)^{-1}&(D-I)^{-1}A\end{bmatrix}$ if and only if $d_{\min}\geq 2$."*
- **Discrepancy**: Proposition 5.2 makes no connectedness assumption. By Proposition 5.2(iii), the nullity of $K$ equals the number of degree-`1` vertices because $D - I$ is diagonal with entries $d_v - 1$. Whenever a graph contains an isolated vertex ($d_v = 0$), its diagonal entry in $D - I$ is $-1 \neq 0$, so $K$ remains invertible despite $d_{\min} = 0 < 2$. (For connected graphs on at least two vertices, having no degree-`1` vertices coincides with $d_{\min} \ge 2$.)
- **Counterexamples**:
  - $K_1$ (`(⊥ : SimpleGraph (Fin 1))`), where $d_{\min} = 0 < 2$ and $K$ is invertible.
  - $K_3 \sqcup K_1$ (`completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))`), a graph with edges and $d_{\min} = 0 < 2$ whose matrix $K$ is invertible.
- **Lean 4 disproofs** (`Papers/arxiv_2011_09385/BlockDecomposition.lean`):
  - `Papers.arxiv_2011_09385.not_isUnit_iharaMatrix_iff_two_le_minDegree_bot_fin_one`
  - `Papers.arxiv_2011_09385.not_isUnit_iharaMatrix_iff_two_le_minDegree_triangle_sum_bot`
- **Sharp repairs** (`Papers/arxiv_2011_09385/BlockDecomposition.lean`):
  - `Papers.arxiv_2011_09385.isUnit_iharaMatrix_iff`: `IsUnit (iharaMatrix G 𝔽) ↔ ∀ v : V, G.degree v ≠ 1`
  - `Papers.arxiv_2011_09385.iharaMatrix_mul_inv_of_forall_degree_ne_one` (explicit two-sided block inverse)
  - `Papers.arxiv_2011_09385.two_le_minDegree_iff_forall_degree_ne_one_of_connected` (equivalence with $d_{\min} \ge 2$ for nontrivial connected graphs)

---

### 4. Proposition 5.3 (`draft.tex:625-630`) — Unnormalized Quadratic Eigenvalue Formula

- **Source location**: `draft.tex:625-630` (`arXiv:2011.09385v1`).
- **Compiled statement**:
  > *"Let $\mu\in\sigma(K)$ with eigenvector $\begin{bmatrix}-\mu \mathbf{y}&\mathbf{y}\end{bmatrix}^T$ and let $\lambda\in\sigma(A)$ such that $A\mathbf{x}=\lambda \mathbf{x}$. If $\mathbf{x}^T\mathbf{y}\neq 0$, then $\mu=\frac{\lambda\pm\sqrt{\lambda^2-4\mathbf{x}^T(D-I)\mathbf{y}}}{2}$."*
- **Discrepancy**: In the proof (`draft.tex:634`), the vector $\mathbf{y}$ is rescaled so that $\mathbf{x}^T\mathbf{y} = 1$, but the proposition statement only assumes $\mathbf{x}^T\mathbf{y} \neq 0$ and omits the normalization denominator $\mathbf{x}^T\mathbf{y}$ in the $4\mathbf{x}^T(D-I)\mathbf{y} / (\mathbf{x}^T\mathbf{y})$ term.
- **Counterexample**: On $K_3$ (`completeGraph (Fin 3)`) with $\mu = 1$, $\lambda = 2$, and $\mathbf{x} = \mathbf{y} = (1, 1, 1)^T$, all hypotheses hold ($\mathbf{x}^T\mathbf{y} = 3 \neq 0$), yet the unnormalized formula produces $(2 \pm \sqrt{2^2 - 4 \cdot 3})/2 = 1 \pm i\sqrt{2} \neq 1 = \mu$.
- **Lean 4 disproofs** (`Papers/arxiv_2011_09385/EigenvalueBounds.lean`):
  - `Papers.arxiv_2011_09385.erratum_iharaMatrix_eigenvalue_formula_completeGraph_three`
  - `Papers.arxiv_2011_09385.not_iharaMatrix_eigenvalue_formula_unnormalized`
- **Sharp repairs** (`Papers/arxiv_2011_09385/EigenvalueBounds.lean`):
  - `Papers.arxiv_2011_09385.iharaMatrix_eigenvalue_eq_of_dotProduct_ne_zero` (includes `/ dotProduct x y`)
  - `Papers.arxiv_2011_09385.iharaMatrix_eigenvalue_eq_of_dotProduct_eq_one` (under `dotProduct x y = 1`)
  - `Papers.arxiv_2011_09385.iharaMatrix_real_eigenvalue_quadratic` and `Papers.arxiv_2011_09385.iharaMatrix_real_eigenvalue_eq_of_dotProduct_eq_one`

---

### 5. Corollary 5.7.1 (`draft.tex:832-836`) — Edge-Vertex Upper Bound Constants

- **Source location**: `draft.tex:832-836` (`arXiv:2011.09385v1`).
- **Compiled statement**:
  > *"If $\rho(A)\geq 2\sqrt{\mathbf{x}^T(D-I)\mathbf{y}}$, then $\rho(B)\leq\frac{\sqrt{2m-n-1}+\sqrt{2m-n-4d_{\min}+3}}{2}$."*
- **Discrepancy**: The corollary misquotes the Das–Kumar / Hong–Shu–Fang bound $\rho(A) \le \sqrt{2m - n + 1}$ with $-1$ in place of $+1$, replacing $2m - n + 1$ by $2m - n - 1$ in the first radicand and $2m - n - 4d_{\min} + 5$ by $2m - n - 4d_{\min} + 3$ in the second.
- **Counterexamples**:
  - On $K_3$ ($n = 3$, $m = 3$, $d_{\min} = 2$), taking $\mathbf{x} = (1,1,1)^T$ and $\mathbf{y} = (1/3,1/3,1/3)^T$, all hypotheses hold while $(\sqrt{2} + 0)/2 = \sqrt{2}/2 < 1 = \rho(B)$.
  - On $K_5$ ($n = 5$, $m = 10$, $d_{\min} = 4$), taking $\mathbf{x} = (1,1,1,1,1)^T$ and $\mathbf{y} = (1/5,\dots,1/5)^T$, **both** literal radicands are strictly positive ($2m - n - 1 = 14 > 0$ and $2m - n - 4d_{\min} + 3 = 2 > 0$), yet $(\sqrt{14} + \sqrt{2})/2 < 3 = \rho(B)$.
- **Lean 4 disproofs** (`Papers/arxiv_2011_09385/SpectralRadiusBounds.lean`):
  - `Papers.arxiv_2011_09385.erratum_realSpectralRadius_upper_bound_completeGraph_three`
  - `Papers.arxiv_2011_09385.erratum_realSpectralRadius_upper_bound_completeGraph_five`
  - `Papers.arxiv_2011_09385.not_realSpectralRadius_upper_bound_literal_corollary`
- **Sharp repairs** (`Papers/arxiv_2011_09385/SpectralRadiusBounds.lean`):
  - `Papers.arxiv_2011_09385.adjSpectralRadius_le_sqrt_two_mul_card_edges_sub_card_add_one` ($\rho(A) \le \sqrt{2m - n + 1}$)
  - `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_le_hong` ($\rho(B) \le (\sqrt{2m - n + 1} + \sqrt{2m - n - 4d_{\min} + 5}) / 2$)

---

### 6. Theorem 2.2 (`draft.tex:145-151`) — Missing $d \ge 2$ Hypothesis

- **Source location**: `draft.tex:145-151` (`arXiv:2011.09385v1`).
- **Compiled statement**:
  > *"Let $G$ be a $d$-regular graph and $A$ the adjacency matrix of $G$. Then the eigenvalues of $B$ are $\pm 1, \frac{\lambda_i \pm \sqrt{\lambda_i^2 - 4(d-1)}}{2}, (i=1,\dots,n)$ where $\lambda_i \in \sigma(A)$ and $\pm 1$ each have multiplicity $m-n$."*
- **Discrepancy**: For a $d$-regular graph on $n$ vertices and $m$ edges, $2m = dn$, so $m \ge n$ holds precisely when $d \ge 2$ (unless $n = 0$). For $d = 1$ (a matching) or $d = 0$ (empty graph), $m < n$, so $m - n < 0$ cannot be an eigenvalue multiplicity, and Ihara's factor $(X^2 - 1)^n$ cancels factors of $(X^2 - 1)$ on the right-hand side rather than leaving $\pm 1$ in $\sigma(B)$.
- **Counterexample**: $K_2$ (`completeGraph (Fin 2)`), a connected $1$-regular graph with $n = 2$ vertices and $m = 1$ edge. Its $2 \times 2$ non-backtracking matrix is $B = 0$, with characteristic polynomial $\lambda^2$ and spectrum $\{0\}$, so $1, -1 \notin \sigma(B(K_2))$ and $m - n = -1 < 0$.
- **Lean 4 disproof** (`Papers/arxiv_2011_09385/RegularIrreducible.lean`):
  - `Papers.arxiv_2011_09385.erratum_regular_spectrum_completeGraph_two`
- **Sharp repairs** (`Papers/arxiv_2011_09385/RegularIrreducible.lean`):
  - `Papers.arxiv_2011_09385.pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix_of_isRegular` (universal polynomial identity holding for all $d \ge 0$, without $2 \le d$)
  - `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_of_isRegularOfDegree`, `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_complex_of_isRegularOfDegree`, `Papers.arxiv_2011_09385.mem_spectrum_nonBacktrackingMatrix_complex_iff_quadratic`, `Papers.arxiv_2011_09385.mem_spectrum_nonBacktrackingMatrix_complex_iff_sqrt`, `Papers.arxiv_2011_09385.rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix`, and `Papers.arxiv_2011_09385.rootMultiplicity_pm_one_charpoly_nonBacktrackingMatrix_eq_sub` (adding $2 \le d$).

---

### 7. Remark 7 (`draft.tex:648-660`) — Eigenvalue Separation Condition for Diagonalizability of $K$

- **Source location**: `draft.tex:648-660` (`arXiv:2011.09385v1`).
- **Compiled statement**:
  > *"Assume that $d \ge 2$ for a given graph $G$. Let $\mathbf{x}$ be an eigenvector of $A$ with associated eigenvalue $\lambda$. ... Since $\mu_1 \neq \mu_2$, we know that $\mathbf{v}_1 \neq \mathbf{v}_2$. ... Since $K \in M_{2n}$, $K$ is diagonalizable."*
- **Discrepancy**: The two quadratic roots $\mu_1, \mu_2 = \frac{\lambda \pm \sqrt{\lambda^2 - 4(d-1)}}{2}$ coincide whenever $\lambda^2 = 4(d - 1)$ (i.e. $\lambda = \pm 2\sqrt{d - 1} \in \sigma(A)$). In particular, every cycle $C_n$ is $2$-regular with $\lambda = 2 \in \sigma(A)$ satisfying $2^2 = 4(2 - 1)$, producing a nontrivial $2 \times 2$ Jordan block in $K$ at $\mu = 1$ (as Remark 6 at `draft.tex:642` itself notes). Thus diagonalizability of $K$ requires $\lambda_i^2 \neq 4(d - 1)$ for every $\lambda_i \in \sigma(A)$ (whereas the surjection $(\mu \mapsto \mu + (d-1)/\mu)''\sigma(K) = \sigma(A)$ in `draft.tex:661-681` holds unconditionally for all $d \ge 2$).
- **Counterexample**: $C_3$ (`cycleGraph 3`), a connected $2$-regular graph where $\mathbf{v} = (\mathbf{0}, \mathbf{1})^T$ satisfies $(K - I)\mathbf{v} = (\mathbf{1}, -\mathbf{1})^T \neq \mathbf{0}$ and $(K - I)^2\mathbf{v} = \mathbf{0}$, so $K$ is not semisimple and has no eigenvector basis over $\mathbb{C}$.
- **Lean 4 disproofs** (`Papers/arxiv_2011_09385/RegularIrreducible.lean`):
  - `Papers.arxiv_2011_09385.erratum_not_isSemisimple_iharaMatrix_cycleGraph_three`
  - `Papers.arxiv_2011_09385.erratum_not_exists_eigenvectorBasis_iharaMatrix_cycleGraph_three`
- **Sharp repairs** (`Papers/arxiv_2011_09385/RegularIrreducible.lean`):
  - `Papers.arxiv_2011_09385.exists_eigenvectorBasis_iharaMatrix_complex` and `Papers.arxiv_2011_09385.isSemisimple_iharaMatrix_complex` (under `∀ i, (G.adjEigenvalues i : ℂ) ^ 2 ≠ 4 * ((d : ℂ) - 1)`)
  - `Papers.arxiv_2011_09385.image_iharaMatrix_spectrum_complex` (unconditional for all $d \ge 2$).
