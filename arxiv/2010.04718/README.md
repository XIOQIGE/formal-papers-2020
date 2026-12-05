# Formalization of *Translation of Tschebotaröw's "The Resolvent Problem"* (`arXiv:2010.04718v1`)

## Formalization Notes

**Source**: Hannah Knight, *English Translation of Tschebotaröw's "The Resolvent Problem"*, `arXiv:2010.04718v1` (translated from N. G. Tschebotaröw, *The Resolvent Problem*, Proceedings of the USSR Academy of Sciences, 1947, pp. 80–95).

None.

## Source & Attribution

- **Title**: *English Translation of Tschebotaröw's "The Resolvent Problem"* (original 1947 Russian article by N. G. Tschebotaröw, *The Resolvent Problem*, Proceedings of the USSR Academy of Sciences, pp. 80–95)
- **Author(s)**: Hannah Knight (translator); N. G. Tschebotaröw (original author)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2010.04718 (`arXiv:2010.04718v1`); arXiv `math.HO` (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algebraic reductions, resolvent-form criteria, and permutation-chain theorems proved or derived in `arXiv:2010.04718v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Tschirnhaus Transformations & Bring–Jerrard Scaling Reduction (`ResolventTransform.lean`)**:
   - Construction of the monic Tschirnhaus-transformed polynomial $F(Y) = \prod_{i \in s} (Y - \varphi(\alpha_i))$ of the same degree as the original splitting polynomial, vanishing at $y_i = \varphi(\alpha_i)$ (equations `(1)`–`(3)`), and closure under composition.
   - Algebraic scaling identity $(r z)^5 + p(r z) + q = q(z^5 + (p / r^4) z + 1)$ for $r^5 = q \ne 0$, reducing the two-parameter Bring–Jerrard quintic to a single-parameter family (equation `(6)`).
   - Cardinality $|A_5| = 60$ of the alternating group of degree $5$ (icosahedral rotation group) and transitivity of the Galois group of an irreducible polynomial on its roots.

2. **Chebotarev's Galois Resolvent Form & Critical-Point Vanishing (`ResolventForm.lean`)**:
   - Definition of the resolvent form $\Phi_G(x; t) = \prod_{\sigma \in G} \sum_{i \in \alpha} t_i x_{\sigma(i)}$ and its multivariate polynomial realization `resolventMvPoly` (equation `(10)`), proof of homogeneity of degree $|G|$, and invariance under permuting the roots $x$ by any $\tau \in G$.
   - Proof that whenever the roots coincide along a set partition $P$ (equation `(11)`) and the parameter sums over each block vanish (equation `(12)`), $\Phi_G(x; t) = 0$; and conversely, over an integral domain with algebraically independent block values, $\Phi_G(x; t) = 0$ implies the block-sum relations hold after permuting the indices by some $\sigma \in G$.

3. **Cycle-Refinement Chains in $A_n$ (`AlternatingChains.lean`)**:
   - Definition of the cycle-partition refinement relation $S_1 \subset S_2$ on `Equiv.Perm α` and total cycle count $c(\sigma)$ (including $1$-cycles / fixed points).
   - Exact decomposition $c(\sigma) = |\mathrm{cycleFactorsFinset}\,\sigma| + (|\alpha| - |\mathrm{supp}\,\sigma|)$, the sign identity $\mathrm{sign}(\sigma) = (-1)^{|\alpha| - c(\sigma)}$, and the parity characterization $\sigma \in A_n \iff c(\sigma) \equiv n \pmod 2$.
   - Proof that along any strict chain $S_1 \subset S_2 \subset \dots \subset S_k$ in $A_n$ with $S_1 \ne 1$, the cycle count drops by at least $2$ per step and starts at $c(S_1) \le n - 2$, yielding Chebotarev's upper bound $k \le \lfloor (n - 1) / 2 \rfloor$ (equation `(15)`).
   - Construction of the explicit nested odd-cycle chain $(1\,2\,3) \subset (1\,2\,3\,4\,5) \subset \dots$ of length $\lfloor (n - 1) / 2 \rfloor$ in $A_n$ for all $n \ge 3$, the floor identity $\lfloor n / 2 \rfloor - \frac{1 + (-1)^n}{2} = \lfloor (n - 1) / 2 \rfloor$ (equation `(14)`), and the tabulated values $(2, 2, 3, 3, 4)$ for $5 \le n \le 9$.

*(Note: Historical background surveys in the paper—such as Abel–Ruffini, Hilbert's 13th problem, and the complex-analytic dimension bound $m_2 \ge q_1$ referenced from Tschebotaröw's 1943 Izvestiya memoir—are expository context rather than theorems proved in `arXiv:2010.04718v1` and are not asserted as axioms.)*

## Module Map

- `Papers/arxiv_2010_04718.lean`: Top-level umbrella importing all modules below.
- `Papers/arxiv_2010_04718/ResolventTransform.lean`: Tschirnhaus transformation, Bring–Jerrard reduction, $|A_5| = 60$, and Galois transitivity.
- `Papers/arxiv_2010_04718/ResolventForm.lean`: Galois resolvent form $\Phi_G(x; t)$, $G$-invariance, homogeneity, and critical-point vanishing criterion.
- `Papers/arxiv_2010_04718/AlternatingChains.lean`: Cycle-partition refinement order, parity of total cycle count, exact maximum chain length $\lfloor (n - 1) / 2 \rfloor$ in $A_n$, and the $5 \le n \le 9$ table.
