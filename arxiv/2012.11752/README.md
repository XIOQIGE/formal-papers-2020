# Some Adjacency-Invariant Spaces on Products of Short Cycles (`arXiv:2012.11752v1`)

Lean 4 formalization of *Some adjacency-invariant spaces on products of short cycles* by
Jeffrey A. Hogan and Joseph D. Lakey (`hl_jfaa_2020.tex`,
`arXiv:2012.11752v1`).

## Source & Attribution

- **Title**: *Some adjacency-invariant spaces on products of short cycles*
- **Author(s)**: Jeffrey A. Hogan, Joseph D. Lakey
- **Copyright**: Copyright © 2020 Jeffrey A. Hogan, Joseph D. Lakey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11752 (`arXiv:2012.11752v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2012_11752.lean`,
  `Papers/arxiv_2012_11752/*.lean`) and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- Built on `Mathlib` and `PaperLib.Combinatorics.SpectralGraph.BoxProduct` in Lean 4 using only
  the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in
  `namespace Papers.arxiv_2012_11752` (and sub-namespaces `.C3`, `.C4`, `.C5`, `.SSL`, `.Errata`).
- Covers Sections 2–5 completely on the Cayley graph `cycleProductGraph m N` over `Fin N → ZMod m`
  (shown equal to `SimpleGraph.addCayley` and isomorphic to
  `SimpleGraph.boxPower N (SimpleGraph.cycleGraph m)`): Lemma 1, Theorems 2 & 6 and Lemmas 3–5 on
  $\mathcal{C}_3^N$; Theorems 7 & 9 and Lemma 8 on $\mathcal{C}_4^N$; and Theorems 10, 13, 14 and
  Lemmas 11–12 on $\mathcal{C}_5^N$.
- Covers Section 6 on $\mathcal{C}_5^4$ ($625$ vertices, truncation radius $K = 3$): Table 1
  two-level cardinalities (`|B_3| = 121`), discrete Fourier transform inversion `graphFourierEquiv`,
  idempotence, self-adjointness, and rank `121` of `spatialCutoffOp` ($Q$) and
  `spectralCutoffOp` ($P$), adjointness of `sslOp` ($PQ$), self-adjointness of $QPQ$,
  injectivity of $P$ on $\mathrm{range}(Q)$ (`spectralCutoffOp_injOn_range_spatialCutoffOp`),
  `121` orthonormal positive-eigenvalue eigenvectors of $QPQ$ (`exists_eigenvectors_q_p_q`) and
  `121` linearly independent positive-eigenvalue eigenvectors of $PQ$ in $\mathrm{range}(P)$
  (`exists_linearIndependent_eigenvectors_sslOp`), invariance and dimension `6` of the
  level-constant truncation $Q(\mathcal{V}_{0,0})$, base-space dimensions
  $\dim \mathcal{W}_{1,0,-1,0} = 4$, $\dim \mathcal{W}_{1,0,1,0} = 3$, and
  $\mathcal{W}_{0,1,\lambda,\mu} = \{0\}$, and explicit nonzero base witnesses on $\Sigma_{1,0}$ and
  $\Sigma_{2,0}$. Numerical `matlab` `svd` plots (`Figs. 2–5`) and the numerical eigenvalue table
  (`Tab. 2`) in Section 6 are outside the algebraic scope aside from the verified level
  cardinalities and base-space witnesses.
- Verified source statement discrepancies are documented with compiling Lean counterexamples and
  repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

- **Section 2 (`Background and notation`, Cayley & box-product structure, Lemma 1, graph Fourier characters)** ->
  [Defs.lean](Papers/arxiv_2012_11752/Defs.lean), [Operators.lean](Papers/arxiv_2012_11752/Operators.lean), [CommutatorFourier.lean](Papers/arxiv_2012_11752/CommutatorFourier.lean)
- **Section 3 (`Adjacency-invariant spaces on C_3^N`, Theorem 2, Lemmas 3–4)** ->
  [Section3Commutator.lean](Papers/arxiv_2012_11752/Section3Commutator.lean)
- **Section 3 (`Adjacency-invariant spaces on C_3^N`, Lemma 5, Theorem 6, level matrix)** ->
  [Section3Invariant.lean](Papers/arxiv_2012_11752/Section3Invariant.lean)
- **Section 4 (`Adjacency-invariant spaces on C_4^N`, Theorems 7 & 9, Lemma 8, level matrix)** ->
  [Section4C4.lean](Papers/arxiv_2012_11752/Section4C4.lean)
- **Section 5 (`Adjacency-invariant spaces on C_5^N`, subadjacencies & annihilating polynomial)** ->
  [Section5Defs.lean](Papers/arxiv_2012_11752/Section5Defs.lean)
- **Section 5 (`Adjacency-invariant spaces on C_5^N`, Theorem 10, Lemma 11)** ->
  [Section5Commutators.lean](Papers/arxiv_2012_11752/Section5Commutators.lean)
- **Section 5 (`Adjacency-invariant spaces on C_5^N`, Lemma 12, Theorem 13)** ->
  [Section5Twisted.lean](Papers/arxiv_2012_11752/Section5Twisted.lean)
- **Section 5 (`Adjacency-invariant spaces on C_5^N`, Theorem 14, `W_{0,1,λ} = {0}`)** ->
  [Section5Invariant.lean](Papers/arxiv_2012_11752/Section5Invariant.lean)
- **Section 6 (`Application to spatio-spectral limiting` on `C_5^4`: Table 1, DFT, `P` injectivity on `range Q`, `121` eigenvectors, `V_{0,0}`, base dims)** ->
  [Section6Fourier.lean](Papers/arxiv_2012_11752/Section6Fourier.lean),
  [Section6FourierBlocks.lean](Papers/arxiv_2012_11752/Section6FourierBlocks.lean),
  [Section6Parity.lean](Papers/arxiv_2012_11752/Section6Parity.lean),
  [Section6EvenBlock.lean](Papers/arxiv_2012_11752/Section6EvenBlock.lean),
  [Section6Injectivity.lean](Papers/arxiv_2012_11752/Section6Injectivity.lean),
  [Section6SSL.lean](Papers/arxiv_2012_11752/Section6SSL.lean)
- **Errata counterexamples & non-vacuity checks** ->
  [Errata.lean](Papers/arxiv_2012_11752/Errata.lean)
- **Umbrella export** ->
  [../arxiv-2012.11752.lean](Papers/arxiv_2012_11752/)

## Formalization Notes

Formalized source: Jeffrey A. Hogan and Joseph D. Lakey, *Some adjacency-invariant spaces on
products of short cycles*, `hl_jfaa_2020.tex` (`arXiv:2012.11752v1`).

Each item below records a mathematical discrepancy found in the compiled TeX source together with
its formal counterexample and repaired statement in Lean 4 (`Papers/arxiv_2012_11752/Errata.lean`
and the section modules).

### 1. Section 2: Sign of inequality in $A_+$ and $N = 1$ Laplacian eigenvalue

- **Source location**: `hl_jfaa_2020.tex`, lines 186 and 199.
- **Statement discrepancy**:
  1. Line 186 writes the eigenvalue of the $N = 1$ graph Laplacian $L = 2I - A$ on
     $\mathcal{C}_m$ for eigenvector $E_k(\ell) = e^{2\pi i k \ell / m}$ as $2 \cos(2\pi k / N)$
     instead of $2 - 2 \cos(2\pi k / m)$.
  2. Line 199 defines $(A_+ f)(v) = \sum_{w \sim v, \, d(v) < d(w)} f(w)$, reversing the strict
     inequality relative to the rest of the paper (line 201 states that $A_+$ is lower
     triangular when vertices are ordered by nondecreasing path distance $d$; lines 224, 266,
     342, 413–417 all use $(A_+ f)(v) = \sum_{w \sim v, \, d(w) < d(v)} f(w)$ mapping $\Sigma_r$
     to $\Sigma_{r+1}$, and $A_- = A_+^*$ mapping $\Sigma_{r+1}$ to $\Sigma_r$).
- **Counterexamples (`Errata.lean`)**: On $\mathcal{C}_3^1$ ($N = 1$):
  - `Errata.c3_n1_lapOp_line186_counterexample`: `lapOp 3 1 (dftChar 3 1 0) 0 = 0`, whereas
    `(2 * cos(2π * 0 / 1)) • dftChar 3 1 0` evaluates to `2` at `0` (`lapOp ≠ (2 cos ...) • E_0`).
  - `Errata.c3_n1_outerAdjOp_reversed_line199_counterexample`: `pathDist 3 1 0 ≤ pathDist 3 1 1`
    and `outerAdjOp 3 1 \mathbf{1}_1 0 = 0`, whereas the reversed sum `innerAdjOp 3 1 \mathbf{1}_1 0 = 1`,
    violating lower-triangularity on line 201.
- **Repaired statements (`Operators.lean`, `CommutatorFourier.lean`)**: `outerAdjOp`
  ($d(w) < d(v)$) and `innerAdjOp` ($d(v) < d(w)$) follow the consistent convention across
  Sections 2–6, and `adjOp_dftChar` / `lapOp_dftChar` prove the general $\mathcal{C}_m^N$
  ($m \ge 3$) eigenvalue formulas $2\sum_j \cos(2\pi k_j / m)$ and
  $2N - 2\sum_j \cos(2\pi k_j / m)$.

### 2. Section 3, Theorem 6 (line 323): Degeneracy of $\mathcal{V}_{r,\lambda}$ when $m(r, 0, \lambda) = 0$

- **Source location**: `hl_jfaa_2020.tex`, line 323.
- **Statement discrepancy**: Line 323 remarks that *"Evidently, $\mathcal{V}_{r,\lambda}$ is
  isomorphic to $\mathcal{W}_{r,\lambda} \times \mathbb{C}^{N+1-r}$"* (interpreting cyclic sums
  $\sum_{k=0}^{N-r} c_k A_+^k f$ as linearly independent across $0 \le k \le N - r$, i.e., a
  $(N + 1 - r)$-dimensional cyclic chain for each nonzero $f \in \mathcal{W}_{r,\lambda}$). When
  $m(r, 0, \lambda) = 0$, however, $A_+ f$ can vanish identically even for $r < N$ and nonzero $f$.
- **Witness (`Errata.lean`)**: On $\mathcal{C}_3^2$ ($N = 2, r = 1, \lambda = 1$, so $N + 1 - r = 2$):
  - `Errata.c3SymmWitness` lies in `C3.baseSpace 2 1 1` and is nonzero (`c3SymmWitness ![1, 0] = 1`,
    `Errata.c3SymmWitness_mem`), yet `outerAdjOp 3 2 c3SymmWitness = 0` and
    `C3.outerMultiplier 2 1 1 0 = 0` (`Errata.c3SymmWitness_outerAdjOp_eq_zero`), collapsing the
    cyclic chain generated by `c3SymmWitness` to $1$ dimension rather than $N + 1 - r = 2$.
- **Formalization (`Section3Invariant.lean`)**: `Section3Invariant.lean` omits the line 323
  isomorphism remark and proves `C3.adjOp_linearCombination_eq_levelMatrix`,
  `C3.adjOp_mem_cyclicSet`, and `C3.adjOp_mem_invariantSpace` directly without assuming
  nonvanishing of $A_+^k f$.

### 3. Section 4, Lemma 8 and Theorem 9: Missing $A_+^k$ factor and upper sum bound $N - r$ vs $2N - r$

- **Source location**: `hl_jfaa_2020.tex`, lines 374–401.
- **Statement discrepancy**:
  1. Lemma 8 (line 374) states $(A_- A_+^{k+1} f)(v) = m(r, k) f(v)$ rather than
     $(A_- A_+^{k+1} f)(v) = m(r, k) (A_+^k f)(v)$ (which its proof on lines 380–382 derives and
     Theorem 9 on lines 393–394 applies).
  2. Theorem 9 (lines 387–401) defines
     $\mathcal{V}_{p,q} = \{ \sum_{k=0}^{N-r} c_k A_+^k f : f \in \mathcal{W}_{p,q,0} \}$ (with
     $r = p + 2q$) and remarks that $\mathcal{V}_{p,q} \simeq \mathcal{W}_{p,q,0} \times
     \mathbb{C}^{N+1-r}$, claiming $\mathcal{V}_{p,q}$ is invariant under $A$ on $\mathcal{C}_4^N$.
     Unlike $\mathcal{C}_3^N$ where $\max d(v) = N$, on $\mathcal{C}_4^N$ the maximum path distance
     is $2N$, so $A_+^k f$ does not vanish in general for $N - r < k \le 2N - r$.
- **Counterexamples (`Errata.lean`)**: On $\mathcal{C}_4^1$ ($N = 1$, $p = q = r = 0$),
  `c4CounterexampleBase = \mathbf{1}_0 \in C4.baseSpace 1 0 0` (`c4CounterexampleBase_mem`)
  satisfies:
  - `(innerAdjOp 4 1 ((outerAdjOp 4 1 ^ 2) c4CounterexampleBase)) (fun _ ↦ 1) = 2` whereas
    `(C4.outerMultiplier 1 0 1 • c4CounterexampleBase) (fun _ ↦ 1) = 0`
    (`c4_lem8_rhs_typo_counterexample`).
  - `outerAdjOp 4 1 c4CounterexampleBase` lies in the truncated span for $k \le N - r = 1$, yet
    `adjOp 4 1 (outerAdjOp 4 1 c4CounterexampleBase) (fun _ ↦ 2) = 2`, while every linear
    combination `c_0 • c4CounterexampleBase + c_1 • outerAdjOp 4 1 c4CounterexampleBase`
    vanishes at vertex `2` (`c4_truncated_span_not_adjOp_invariant`).
  - Additionally, on $\mathcal{C}_4^2$ ($N = 2, p = 1, q = 0, r = 1$), `Errata.c4BaseWitness` lies
    in `C4.baseSpace 2 1 0` (`c4BaseWitness_mem`) with
    `(outerAdjOp 4 2 ^ 2) c4BaseWitness ![2, 1] = 2 ≠ 0`
    (`c4BaseWitness_outerAdjOp_sq_ne_zero`) at $k = 2 > N - r = 1$.
- **Repaired statements (`Section4C4.lean`)**: `C4.innerAdjOp_outerAdjOp_pow` proves
  `innerAdjOp 4 N ((outerAdjOp 4 N ^ (k + 1)) f) = outerMultiplier N (p + 2 * q) k • (outerAdjOp 4 N ^ k) f`,
  and extending the sum range to $k \le 2N - (p + 2q)$ (matching `C4.outerAdjOp_pow_eq_zero_of_lt`)
  restores $A$-invariance (`C4.adjOp_mem_invariantSpace`) with a $(2N + 1 - r) \times (2N + 1 - r)$
  tridiagonal level matrix (`C4.adjOp_linearCombination_eq_levelMatrix`).

### 4. Section 5, Theorem 10: Sign of $R_1$ and internal commutator $[I_-, I_+]$

- **Source location**: `hl_jfaa_2020.tex`, lines 455–472.
- **Statement discrepancy**: Theorem 10 states $C = [A_-, A_+] = (2(N - q) - 3p) I + R_1$ on
  vectors supported in $\Sigma_{p,q}$ in $\mathcal{C}_5^N$. Two sign/counting adjustments arise in
  its derivation:
  1. In the external commutator $[E_-, E_+]$ (lines 455–458), the in-and-out reflection paths
     belong to $E_+ E_-$ (which carries a minus sign in $C = A_- A_+ - A_+ A_-$), yielding
     $(2(N - q) - 3p) I - R_1$ rather than $+R_1$ (matching Theorem 2 on $\mathcal{C}_3^N$).
  2. In the internal commutator $[I_-, I_+]$ (lines 460–465), a vertex $v \in \Sigma_{p,q}$ has
     $p$ level-$1$ coordinates (contributing $p f(v)$ to $I_- I_+ f(v)$) and $q$ level-$2$
     coordinates (contributing $q f(v)$ to $I_+ I_- f(v)$). Hence $[I_-, I_+] f = (p - q) f$,
     which vanishes only when $p = q$.
  Combining both parts gives $C f = (2N - 2p - 3q) f - R_1 f$.
- **Counterexamples (`Errata.lean`)**:
  - On $\mathcal{C}_5^1$ ($N = 1$), `c5Thm10SignWitness = \mathbf{1}_1` is supported in
    $\Sigma_{1,0}$ (`c5Thm10SignWitness_mem`, $p = 1, q = 0$), and satisfies
    `commOp 5 1 c5Thm10SignWitness (fun _ ↦ 1) = 0`, whereas the source formula
    `((2(1 - 0) - 3) • c5Thm10SignWitness + R_1 c5Thm10SignWitness)` evaluates to `-1` at `1`
    (`c5_thm10_sign_counterexample`).
  - On $\mathcal{C}_5^1$, `c5Thm10IntWitness = \mathbf{1}_2` is supported in $\Sigma_{0,1}$
    (`c5Thm10IntWitness_mem`, $p = 0, q = 1$), and satisfies
    `((I_- ∘ₗ I_+ - I_+ ∘ₗ I_-) c5Thm10IntWitness) (fun _ ↦ 2) = -1 ≠ 0`
    (`c5_thm10_internal_comm_counterexample`).
- **Repaired statements (`Section5Commutators.lean`)**: `C5.commOp_ext_eq_of_supportedOn`
  ($[E_-, E_+] f = (2(N - q) - 3p) f - R_1 f$), `C5.commOp_int_eq_of_supportedOn`
  ($[I_-, I_+] f = (p - q) f$), and `C5.commOp_eq_of_supportedOn`
  ($C f = (2N - 2p - 3q) f - R_1 f$).

### 5. Section 5, Lemma 12 (, part (ii)): Twisted commutator $[R_1, I_+] = -[A_0, I_+]$

- **Source location**: `hl_jfaa_2020.tex`, lines 517–557.
- **Statement discrepancy**: Lemma 12(ii) states that if $f$ supported in $\Sigma_{p,q}$ is a
  $\lambda$-eigenvector of $R_1$, then $A_{(p,q) \to (p-1,q+1)} f$ is a $\lambda$-eigenvector of
  $R_1$ on $\Sigma_{p-1,q+1}$. In the proof (line 551), for $w \in \Sigma_{p-1,q+1}$ with
  $d_\nu(w) = 2$, the reduction $w_\nu^-$ acquires $\nu$ as an additional level-$1$ coordinate
  ($d_\nu(w_\nu^-) = 1$), so summing $\rho_k f(w_\nu^-)$ over $\{k : d_k(w) = 1\}$ omits the
  $k = \nu$ term $\rho_\nu f(w_\nu^-)$. Summing that omitted term over $\{ \nu : d_\nu(w) = 2 \}$
  gives the twisted outer adjacency $\widetilde{I}_+ f = (A_0 I_+ - I_+ A_0) f$.
- **Counterexample (`Errata.lean`)**: On $\mathcal{C}_5^3$ ($N = 3$), `c5Lem12Counterexample`
  belongs to `C5.eigenBaseSpace 3 2 0 0 0` (`c5Lem12Counterexample_mem`, with $p = 2, q = 0,
  \lambda = 0$, annihilated by $E_-$, $I_-$, $A_0$, and $R_1$), yet
  `C5.levelOneReflectOp 3 (C5.intOuterAdjOp 3 c5Lem12Counterexample) ![0, 1, 2] = -1 ≠ 0`
  (`c5_lem12_part2_counterexample`).
- **Repaired statement (`Section5Twisted.lean`, `Section5Invariant.lean`)**:
  `C5.levelOneReflectOp_intOuterAdjOp` establishes the exact commutator identity
  `[R_1, I_+] = -[A_0, I_+]`, equivalently `[R_1 + A_0, I_+] = 0`
  (`C5.levelOneReflectOp_add_neutralAdjOp_comm_intOuterAdjOp`), which suffices to preserve
  `invariantSpace` under $R_1$ (`C5.levelOneReflectOp_mem_invariantSpace`) and hence under $A$
  (`C5.adjOp_mem_invariantSpace`, `C5.adjOp_mem_eigenInvariantSpace`).

### 6. Section 6, lines 725 and 728: Self-adjointness of $PQ$ and polynomiality of $FPQ$ in $A$

- **Source location**: `hl_jfaa_2020.tex`, lines 725 and 728.
- **Statement discrepancy**:
  1. Line 725 states *"the self-adjoint operator $PQ$ has 121 linearly independent eigenvectors"*.
     Since $P = F^{-1} Q F$ and $Q$ are self-adjoint projections (`SSL.spectralCutoffOp_isSelfAdjoint`,
     `SSL.spatialCutoffOp_isSelfAdjoint`), the adjoint of $P Q$ is $Q P$ (`SSL.sslOp_adjoint`), and
     $P Q$ is not self-adjoint on $\mathcal{C}_5^4$ ($K = 3$).
  2. Line 728 claims *"$FPQ$ is a polynomial in the adjacency operator"*. Every polynomial in $A$
     commutes with $A$, whereas $F P Q$ does not commute with $A$ on $\mathcal{C}_5^4$.
- **Counterexamples (`Errata.lean`)**: On $\mathcal{C}_5^4$ ($K = 3$), let
  `originDelta` $= \delta_0$ and `targetDelta1122` $= \delta_{(1,1,2,2)}$ ($d(1,1,2,2) = 6 > 3$):
  - `Errata.c5_sslOp_originDelta_at_1122` and `Errata.c5_sslOp_not_selfAdjoint`:
    $\langle P Q \delta_0, \delta_{(1,1,2,2)} \rangle = 6 / 625 \neq 0 = \langle \delta_0, P Q \delta_{(1,1,2,2)} \rangle$.
  - `Errata.c5_fpq_not_comm_adjOp`:
    `(graphFourierOp 5 4 ∘ₗ sslOp ∘ₗ adjOp 5 4) originDelta ![2, 2, 0, 0] = 0`, whereas
    `(adjOp 5 4 ∘ₗ graphFourierOp 5 4 ∘ₗ sslOp) originDelta ![2, 2, 0, 0] = 2`.
  - `Errata.c5_fpq_not_poly_in_adjOp`:
    `∀ p : Polynomial ℂ, graphFourierOp 5 4 ∘ₗ sslOp ≠ Polynomial.aeval (adjOp 5 4) p`.
- **Repaired statements (`Section6Fourier.lean`, `Section6Injectivity.lean`)**:
  `SSL.sslOp_adjoint` proves $\langle P Q f, g \rangle = \langle f, Q P g \rangle$,
  `SSL.spatialCutoff_spectralCutoff_spatialCutoff_isSelfAdjoint` establishes self-adjointness of
  $Q P Q$, `SSL.spectralCutoffOp_injOn_range_spatialCutoffOp` proves $P$ is injective on
  $\mathrm{range}(Q)$, `SSL.exists_eigenvectors_q_p_q` constructs `121` orthonormal positive-eigenvalue
  eigenvectors $\{u_i\}$ of $Q P Q$ in $\mathrm{range}(Q)$, and
  `SSL.exists_linearIndependent_eigenvectors_sslOp` deduces that $\{P u_i\}$ are `121` linearly
  independent positive-eigenvalue eigenvectors of $P Q$ in $\mathrm{range}(P)$.

### 7. Section 6, line 750: $\ker A_0$ vs $\ker A_-$ on $\Sigma_{1,0}$

- **Source location**: `hl_jfaa_2020.tex`, line 750.
- **Statement discrepancy**: Line 750 writes *"This implies that the $1$-eigenspaces of $R_1$ on
  $\Sigma_{1,0}$ in the kernel of $A_0$ can have dimension at most three."* The preceding sentence
  (lines 746–749, orthogonality to constants on $\Sigma_{1,0}$) describes $\ker A_-$ (specifically
  $\ker E_-$), whereas $A_0$ vanishes identically on $\Sigma_{1,0}$, leaving the literal space
  $\{f \text{ supported in } \Sigma_{1,0} \mid R_1 f = f,\, A_0 f = 0\}$ $4$-dimensional.
- **Counterexample (`Errata.lean`)**: On $\mathcal{C}_5^4$, `Errata.c5_line750_ker_a0_counterexample`
  shows that `Errata.c5Line750Ind` $= \mathbf{1}_{\Sigma_{1,0}}$ lies in
  `Errata.c5Line750KerA0Space` (`R_1 f = f` and `A_0 f = 0`), yet `(E_- f)(0) = 8 ≠ 0`, and
  `Module.finrank ℂ c5Line750KerA0Space = 4 > 3`.
- **Repaired statement (`Section6SSL.lean`)**: `finrank_eigenBaseSpace_1_0_pos` proves
  $\dim_{\mathbb{C}} \mathcal{W}_{1,0,1,0} = 3$ using the exact kernel condition
  `extInnerAdjOp 4 f = 0`.
