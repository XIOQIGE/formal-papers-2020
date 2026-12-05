# Integrable Extensions of Adler's Map via Grassmann Algebras

Complete, `sorry`-free Lean 4 formalization of P. Adamopoulou, S. Konstantinou-Rizos, and
G. Papamikos, *"Integrable extensions of Adler's map via Grassmann algebras"*
(`arXiv:2012.15121v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

- [`Papers/arxiv_2012_15121.lean`](Papers/arxiv_2012_15121/): Root umbrella module re-exporting all
  seven modules of the formalization.
- [`GrassmannYangBaxter.lean`](Papers/arxiv_2012_15121/GrassmannYangBaxter.lean) (Section 2, Eqs. (1)–(7)):
  - Grassmann algebra $\Gamma(n) = \Gamma(n)_0 \oplus \Gamma(n)_1$ over a field $F$ of
    characteristic zero (`grassmannGrading`, `GrassmannEven`, `GrassmannOdd`), canonical
    anticommuting generators $\theta_1, \dots, \theta_n$ (`grassmannTheta`,
    `grassmannTheta_anticomm`, `grassmannTheta_sq`), and invertibility of bosonic shifts
    $s - \chi_1 \psi_2$ (`isUnit_sub_grassmannOddMul`, `inv_sub_grassmannOddMul`).
  - Block supermatrices (`GrassmannBlockMatrix`), supertrace $\mathrm{str}$ (`grassmannSupertrace`),
    and superdeterminant / Berezinian $\mathrm{sdet}$ (`grassmannSuperdet`,
    `grassmannSuperdet_eq_dual_schur`, `grassmannSuperdet_dual_schur_counterexample`).
  - Phase spaces $V_n^{k,l}$ and $V_n^{1,2}$ (`GrassmannPhaseSpace`, `GrassmannState12`),
    permutation maps (`swap12`, `map12`, `map23`, `map13`), the parametric Yang--Baxter equation
    (`IsParametricYangBaxterOn`), matrix refactorization problems (`IsLaxRefactorizationOn`,
    `supertrace_mul_invariant_of_lax`), and invariants / anti-invariants (`IsInvariantOn`,
    `IsAntiInvariantOn`).
- [`ClassicalAdler.lean`](Papers/arxiv_2012_15121/ClassicalAdler.lean) (Section 3, Eq. (8), Part 1):
  - Classical Adler map $R_{a,b}$ (`classicalAdlerMap`), sum conservation
    (`classicalAdlerMap_sum`), involutivity (`classicalAdlerMap_involutive`), closed-form $k$-th
    iterate (`classicalAdlerMap_iterate`), Casimir conservation (`classicalAdlerMap_casimir`),
    and parametric Yang--Baxter property (`classicalAdlerMap_isParametricYangBaxter`).
- [`GrassmannAdler.lean`](Papers/arxiv_2012_15121/GrassmannAdler.lean) (Section 3, Eqs. (9)–(12), Part 2):
  - Grassmann-extended Adler map $S_{a,b}$ over $\Gamma(n)$ (`grassmannAdlerMap`), domain
    preservation (`grassmannAdlerMap_mem_domain`), and $(2 \mid 1) \times (2 \mid 1)$ Lax
    supermatrix $\mathcal{L}_a(x, \chi_1, \chi_2)$ (`adlerLaxSupermatrix`) with constant
    superdeterminant $a - \lambda$ (`grassmannSuperdet_adlerLaxSupermatrix`) and Lax
    refactorization (`isLaxRefactorizationOn_grassmannAdler`).
- [`GrassmannAdlerInvariants.lean`](Papers/arxiv_2012_15121/GrassmannAdlerInvariants.lean) (Section 3, Eqs. (13)–(16),
  Part 3):
  - Proposition 3.0.1 (`proposition_YB_n`): invariants $I_1, I_2$ derived from
    $\mathrm{str}(\mathcal{L}_b \mathcal{L}_a)$, $I_3$ verified by direct computation,
    anti-invariants $J_1, J_2$, and $I_4 = J_1 J_2$ over $\Gamma(n)$, plus the bosonic limit
    reduction of Remark 3.0.2 (`bosonicEmbedState`, `grassmannAdlerMap_bosonic_limit`).
- [`GrassmannAdlerYangBaxter.lean`](Papers/arxiv_2012_15121/GrassmannAdlerYangBaxter.lean) (Section 3, Part 4):
  - Proof of the parametric Yang--Baxter equation $S^{12}_{a,b} \circ S^{13}_{a,c} \circ S^{23}_{b,c} =
    S^{23}_{b,c} \circ S^{13}_{a,c} \circ S^{12}_{a,b}$ over $\Gamma(n)$ for arbitrary $n \in \mathbb{N}$
    (`grassmannAdlerMap_isParametricYangBaxter`).
- [`GammaOneReduction.lean`](Papers/arxiv_2012_15121/GammaOneReduction.lean) (Section 4, Eqs. (17)–(19), Part 1):
  - Algebra isomorphism $\Gamma(1) \simeq_F F[\theta]/(\theta^2)$ (`gammaOneAlgEquiv`),
    coefficient equivalences (`gammaOneEvenEquiv`, `gammaOneOddEquiv`, `gammaOnePhaseEquiv`), and
    reduction of $S_{a,b}$ over $\Gamma(1)$ to the 6-dimensional commutative map
    (`gammaOneAdlerMap`, `gammaOnePhaseEquiv_grassmannAdlerMap`).
  - Proposition 4.0.1 (`proposition_G1`): parametric Yang--Baxter property and invariants
    $I_1, I_2, I_3$ in the $\Gamma(1)$ reduction (Eqs. (17)–(19)).
  - Remark 4.0.2 (`remark_4_3_non_invariance`, `remark_4_3_anti_invariance_all_params`): explicit
    witnesses showing $J_1, J_2$ are not anti-invariants (for all parameters over characteristic
    zero) and $I_4$ is not an invariant when $a \neq b$.
  - Remark 4.0.4 (`gammaOneAdlerMap_iterate`): closed-form $k$-th iterate of $S_{a,b}$ over
    $\Gamma(1)$ via the 2-periodic classical Adler map and constant $2 \times 2$ fiber matrices.
- [`GammaOneIntegrability.lean`](Papers/arxiv_2012_15121/GammaOneIntegrability.lean) (Section 4, Eq. (20), Part 2):
  - Definition 4.0.1 (`IsLiouvilleIntegrableOn`) and Theorem 4.0.3
    (`gammaOneAdlerMap_liouville_integrable`): complete Liouville integrability of the
    6-dimensional map (Eqs. (17)–(18)) with respect to the rank-4 Poisson bracket (Eq. (20)) for
    $N = 2$ involutive invariants $I_2, I_3$ and $M = 2$ Casimir invariants $C_1, C_2$ (including
    the orbit-averaging construction `gammaOneCasimirC2_orbit_average`, rank-4 Poisson matrix
    `gammaOnePoissonMatrix_rank`, and Poisson-bracket preservation
    `gammaOneJacobian_preserves_poisson`).

## Scope

Every mathematical definition, proposition, theorem, remark, and proof in Sections 2–4 of
`arXiv:2012.15121v1` is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 5 contains concluding remarks and an open
generalization question on $(3 \times 2^n)$-dimensional hierarchies over $\Gamma(n)$ for $n \ge 2$,
which is not stated as a theorem in the source paper.

## Formalization Notes

- **Section 2 (`main.tex`, lines 135–137), dual Schur complement identity for the superdeterminant**:
  - **Printed formula**:
    $$\mathrm{sdet}(M) = \det(P - \Pi L^{-1} \Lambda)\det(L^{-1}) = \det(P^{-1})\det(L - \Lambda P^{-1}\Pi).$$
  - **Counterexample**: For $F = \mathbb{Q}$ and $n = 1$, take the $(1 \mid 1)$ block-diagonal
    supermatrix $M = \mathrm{diag}(2, 3)$ with $P = (2)$, $L = (3)$, and $\Pi = \Lambda = 0$. Both
    $P$ and $L$ are invertible, and $\mathrm{sdet}(M) = 2/3$, whereas
    $\det(P^{-1})\det(L - \Lambda P^{-1}\Pi) = (1/2)\cdot 3 = 3/2 \neq 2/3$
    (proved in `Papers.arxiv_2012_15121.grassmannSuperdet_dual_schur_counterexample` in
    [`GrassmannYangBaxter.lean`](Papers/arxiv_2012_15121/GrassmannYangBaxter.lean)).
  - **Formalization**: When both $P$ and $L$ are invertible, the right-hand side is inverted:
    $$\mathrm{sdet}(M) = \det(P)\det(L - \Lambda P^{-1}\Pi)^{-1}$$
    (proved in `Papers.arxiv_2012_15121.grassmannSuperdet_eq_dual_schur` in
    [`GrassmannYangBaxter.lean`](Papers/arxiv_2012_15121/GrassmannYangBaxter.lean)).

- **Section 4, Remark 4.0.2 (`main.tex`, lines 307–309), non-invariance of $I_4 = J_1 J_2$ and cross-reference**:
  - **Parameter guard for $I_4$**: Remark 4.0.2 states that $I_4 = J_1 J_2 = \chi_1 \psi_1 \chi_2 \psi_2$
    is not an invariant of the $\Gamma(1)$ map (Eqs. (17)–(18)). This holds whenever $a \neq b$; at
    the degenerate parameter locus $a = b$, the map reduces to the pure swap
    $(x, \chi_1, \chi_2, y, \psi_1, \psi_2) \mapsto (y, \psi_1, \psi_2, x, \chi_1, \chi_2)$, which
    leaves $I_4$ invariant. Accordingly, `Papers.arxiv_2012_15121.remark_4_3_non_invariance` in
    [`GammaOneReduction.lean`](Papers/arxiv_2012_15121/GammaOneReduction.lean) states the non-invariance of $I_4$ under the
    sharp hypothesis $a \neq b$, while `Papers.arxiv_2012_15121.remark_4_3_anti_invariance_all_params`
    verifies that $J_1$ and $J_2$ fail to be anti-invariants for all $a, b$ over any field of
    characteristic zero.
  - **Cross-reference**: In `main.tex`, line 308, Remark 4.0.2 cites Proposition 4.0.1 (via an
    equation-reference macro pointing to the `G1 prop` label) for $I_4 = J_1 J_2$, whereas $I_4$ is
    introduced in Proposition 3.0.1.

## Source & Attribution

- **Title**: *Integrable extensions of Adler's map via Grassmann algebras*
- **Author(s)**: P. Adamopoulou, S. Konstantinou-Rizos, G. Papamikos
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: <https://arxiv.org/abs/2012.15121> (`arXiv:2012.15121v1`); arXiv `nlin.SI` (2020).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.
