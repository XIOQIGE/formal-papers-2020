# Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads (`arXiv:2003.03394v1`)

Lean 4 formalization of the mathematical foundations, algorithms, lemmas, worked example, and
security-metric properties of *Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads*
by Ikram Ullah, Umar Hayat, and Miguel D. Bustamante (`arXiv:2003.03394v1`; *Entropy* **2020**,
*22*, 454).

## Formalization Notes

Source paper: Ikram Ullah, Umar Hayat, and Miguel D. Bustamante, *Image Encryption Using Elliptic
Curves and Rossby/Drift Wave Triads*, `arXiv:2003.03394v1` (*Entropy* **2020**, *22*, 454; DOI:
`10.3390/e22040454`).

All notes below refer to the compiled LaTeX file `entropy-750414-english.tex` of
`arXiv:2003.03394v1`. Each discrepancy is accompanied by a compiling counterexample on canonical
carriers alongside the amended statement proved under standard Lean axioms.

---

### 1. Sign in the Inverse Rational Transformation $D$ (`entropy-750414-english.tex:203-208`, )

- **Compiled text**: States that the rational transformation  (`lines 198-200`),
  $$\frac{k_1}{k_3} = \frac{X}{Y^2 + D^2}, \qquad
    \frac{l_1}{k_3} = \frac{X}{Y}\left(1 - \frac{D}{Y^2 + D^2}\right), \qquad
    \frac{l_3}{k_3} = \frac{D - 1}{Y},$$
  is bijective with inverse mapping  (`lines 205-207`) printing
  $$D = \frac{k_3 (k_3 k_1 - l_1 l_3)}{k_1 (k_3^2 + l_3^2)}.$$
- **Formalization note**: In Bustamante and Hayat (2013), the numerator of $D$ carries a plus sign
  $k_3 k_1 + l_1 l_3$, so that
  $(k_3 l_1 - k_1 l_3)^2 + (k_3 k_1 + l_1 l_3)^2 = (k_1^2 + l_1^2)(k_3^2 + l_3^2)$ and
  $Y^2 + D^2 = \frac{k_3^2 (k_1^2 + l_1^2)}{k_1^2 (k_3^2 + l_3^2)}$. With the minus sign
  $k_3 k_1 - l_1 l_3$, composing  with printed  does not recover
  $(k_1/k_3, l_1/k_3, l_3/k_3)$, including on exact integer resonant triads with $k_3 > 0$ such as
  $(k_1, l_1, k_2, l_2, k_3, l_3) = (-91, -169, 96, 116, 5, -53)$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2003_03394.koppResonantExample_isResonant` and
    `Papers.arxiv_2003_03394.xydOfWaveVectorsPrinted_not_inverse_counterexample`
    (`Papers/arxiv_2003_03394/RossbyTriads.lean`).
  - Repaired mutual inverses and equivalence:
    `Papers.arxiv_2003_03394.waveRatiosOfXYD_xydOfWaveVectors`,
    `Papers.arxiv_2003_03394.xydOfWaveVectors_waveRatiosOfXYD`, and
    `Papers.arxiv_2003_03394.waveRatiosXYDEquivRat`
    (`Papers/arxiv_2003_03394/RossbyTriads.lean`).

---

### 2. Typographical Placement of the Sextic Factor in $l_1 / k_3$ (`entropy-750414-english.tex:220-224`, )

- **Compiled text**: Displays the auxiliary-parameter expression  for $l_1 / k_3$ with
  the degree-$6$ polynomial factor $[a^6 + 2a^5 + \dots - (3b^2 + 1)^2(3b^2 + 6b - 1)]$ inside a
  multi-line `\begin{matrix}...\end{matrix}` denominator block alongside
  $2(11 - 2a^2)b^2 + (a^2 + 1)^2 - 16ab + 9b^4$.
- **Formalization note**: In Hayat et al. (2019) and in the authors' numerical triad table
  (`Table 4`, ), that degree-$6$ polynomial multiplies $a^2 + b(2 - 3b) + 1$ in the
  numerator of $l_1 / k_3$, while the quartic denominator factor is
  $2(11 - 3a^2)b^2 + (a^2 + 1)^2 - 16ab + 9b^4$ (matching ). At the paper's initial
  grid point $(a, b) = (-10541/10000, -10541/10000)$ (as well as at $(a, b) = (3, 1)$), the
  as-printed expression has non-vanishing denominators and mode norms yet does not satisfy the
  resonant frequency relation $\omega_1 + \omega_2 = \omega_3$, whereas the amended formula
  satisfies $\omega_1 + \omega_2 = \omega_3$ identically over any field (off the zero-denominator
  locus) and reproduces all $16$ triads of `Table 4`.
- **Lean declarations**:
  - Counterexamples: `Papers.arxiv_2003_03394.hayatRatiosPrinted_not_resonant_counterexample`
    and `Papers.arxiv_2003_03394.hayatRatiosPrinted_not_resonant_at_three_one`
    (`Papers/arxiv_2003_03394/RossbyTriads.lean`).
  - Repaired resonance theorem: `Papers.arxiv_2003_03394.hayatRatios_resonance`
    (`Papers/arxiv_2003_03394/RossbyTriads.lean`) and `Table 4` reproduction
    `Papers.arxiv_2003_03394.exampleTriadsList_waveTriads`
    (`Papers/arxiv_2003_03394/ExampleAndMetrics.lean`).

---

### 3. Affine vs. Projective Point Count on Mordell Curves (`entropy-750414-english.tex:236`, )

- **Compiled text**: States *"For $p \equiv 2 \pmod{3}$, there are exactly $p + 1$ points
  $(x, y) \in \mathbb{F}_p^2$ satisfying the congruence (\ref{MMEC}), see [41] for further
  details."*
- **Formalization note**: Washington [41] (`\cite{Wash}`) counts projective $\mathbb{F}_p$-rational
  points $\#E(\mathbb{F}_p) = p + 1$, which includes the point at infinity $\mathcal{O}$. Because
  $x \mapsto x^3$ is bijective on $\mathbb{F}_p$ for every prime $p \equiv 2 \pmod 3$, each
  $y \in \mathbb{F}_p$ determines a unique $x \in \mathbb{F}_p$ with $y^2 = x^3 + c$, so the set of
  affine solutions $(x, y) \in \mathbb{F}_p^2$ has cardinality $p$ (and never $p + 1$), while the
  projective point count including $\mathcal{O}$ equals $p + 1$.
- **Lean declarations**:
  - Affine projection equivalence and exact affine count ($= p$, $\neq p + 1$, instantiated on
    $p = 293, c = 247$): `Papers.arxiv_2003_03394.mordellAffineYEquiv`,
    `Papers.arxiv_2003_03394.card_affineMordellFinset`,
    `Papers.arxiv_2003_03394.card_affineMordellFinset_ne_succ`, and
    `Papers.arxiv_2003_03394.card_affineMordellFinset_293_247`
    (`Papers/arxiv_2003_03394/MordellSBox.lean`).
  - Projective point count ($= p + 1$): `Papers.arxiv_2003_03394.mordellCurve_pointCount` and
    `Papers.arxiv_2003_03394.natCard_mordellCurve_point`
    (`Papers/arxiv_2003_03394/MordellSBox.lean`).

---

### 4. Inner-Loop `break` and `Y = Y - {y}` Scope in S-Box Generation (`entropy-750414-english.tex:299-313`, )

- **Compiled text**: In `Algorithm 1`, `break;` appears inside `\If{$y \neq 0$}`
  (`line 306`) and `Y = Y - {y}` appears outside the inner `\For{$y \in Y$}` loop (`line 312`).
- **Formalization note**: Whenever $x^3 + c \pmod p$ is a quadratic non-residue (or $0$), the inner
  loop visits the remainder of $Y$ without breaking and `Y = Y - {y}` removes the final element of
  $Y$ even though it did not match $x$. On the `Example 1` parameters $(p, t, S) = (293, 2, 2589)$
  ($c \equiv 247 \pmod{293}$), $x = 1$ gives $1^3 + 247 = 248$ (a quadratic non-residue mod $293$),
  so literal execution deletes $y = 146$ from $Y$ at $x = 1$ and omits $146$ from the output byte
  list, yielding fewer than $256$ bytes. Executing `Y = Y - {y}` and `break` inside the matching
  branch `\If{$y^2 \equiv x^3 + c \pmod p$}` produces the exact $p$-element naturally ordered
  affine Mordell curve for every odd prime $p \equiv 2 \pmod 3$, guaranteeing a $256$-element
  bijective S-box whenever $p \ge 257$ and reproducing `Table 1` (`p = 1607`) and `Example 1`
  (`p = 293`).
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2003_03394.not_mem_alg1LiteralSBoxBytes_293` and
    `Papers.arxiv_2003_03394.alg1LiteralSBoxBytes_counterexample_293`
    (`Papers/arxiv_2003_03394/MordellSBox.lean`).
  - Repaired equivalence and bijectivity:
    `Papers.arxiv_2003_03394.alg1Run_fst_eq_naturallyOrderedMordellPoints`,
    `Papers.arxiv_2003_03394.alg1SBoxBytes_eq_naturalSBoxBytes`, and
    `Papers.arxiv_2003_03394.mordellSBoxPerm`
    (`Papers/arxiv_2003_03394/MordellSBox.lean`).

---

### 5. Outer-Loop Termination Guard in Triad Generation (`entropy-750414-english.tex:376-390`, )

- **Compiled text**: In `Algorithm 2`, the outer `\For{$c_2 \in [1, c_1]$}` loop
  ends with an unguarded `break;` (`line 389`) after the inner `\For{$k_3 \in \mathcal{A}_3$}`
  loop.
- **Formalization note**: An unguarded `break;` at `line 389` exits the outer loop after inspecting
  only $c_2 = 1$, returning at most $\#\mathcal{A}_3$ triads. On the `Section 4.3` experimental
  parameters for $256 \times 256$ images ($mn = 65536$, $\mathcal{A}_3 = \{401, 406, \dots, 691\}$
  of cardinality $59$), this yields at most $59 < 65536$ triads (whereas `Lemma 2` analyzes the
  nested scan across all $c_1 n_3 = n_1 n_2 n_3$ candidates). Guarding outer termination by
  `#T = mn` repairs the loop and matches `Lemma 2`.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2003_03394.alg2LiteralTriads_length_lt_target_counterexample`
    (`Papers/arxiv_2003_03394/Cryptosystem.lean`).
  - Repaired generator and complexity bounds: `Papers.arxiv_2003_03394.alg2GenerateTriads`,
    `Papers.arxiv_2003_03394.alg2GenerateTriads_steps_le`, and
    `Papers.arxiv_2003_03394.schemeWorstCaseSteps_isBigO`
    (`Papers/arxiv_2003_03394/Cryptosystem.lean`).

---

### 6. Triad Trace Grouping in `Algorithm 3` vs. `Example 1` (`entropy-750414-english.tex:406, 496-503`, , )

- **Compiled text**: `Algorithm 3` (, `line 406`) writes
  $\mathrm{Tr}(j) := |r k_{j1}| + |l_{j1}| + |k_{j2}|$, and `Example 1` (`lines 485-503`,
  `Table 5` ) reports $\beta_{\stackrel{*}{T}}(2, 2589)(1) = 188, \dots$ for the $16$
  triads of `Table 4` with $S_P = 2589$, $t = 2$, and $r = 1295$.
- **Formalization note**: Evaluating $(|r k_{11}| + |l_{11}| + |k_{12}| + S_P) \bmod 256$ at
  $\Delta_1 = (-1128, 1152, 1529, 668, 401, 1820)$ gives
  $(1295 \cdot 1128 + 1152 + 1529 + 2589) \bmod 256 = 174 \neq 188$, whereas taking a single
  enclosing absolute value $|r k_{j1} + l_{j1} + k_{j2}|$ gives
  $(|1295 \cdot (-1128) + 1152 + 1529| + 2589) \bmod 256 = 188$ and reproduces all $16$ entries of
  `Table 5` and `Table 6`. Both trace functions yield exact
  invertible encryption/decryption; both are formalized and verified in Lean.
- **Lean declarations**:
  - Discrepancy on $\Delta_1$ and full `Table 5`–`Table 6` verification under `triadTraceSumAbs`:
    `Papers.arxiv_2003_03394.examplePRNGPrinted_head_ne_188`,
    `Papers.arxiv_2003_03394.examplePRNGSumAbs_eq_table5`, and
    `Papers.arxiv_2003_03394.exampleDiffusedImage_eq_table6`
    (`Papers/arxiv_2003_03394/ExampleAndMetrics.lean`).

## Source & Attribution

- **Title**: *Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads*
- **Author(s)**: Ikram Ullah, Umar Hayat, Miguel D. Bustamante
- **Copyright**: Copyright © 2020 Ikram Ullah, Umar Hayat, Miguel D. Bustamante
- **Source**: https://arxiv.org/abs/2003.03394 (`arXiv:2003.03394v1`); DOI:
  https://doi.org/10.3390/e22040454; *Entropy* **2020**, *22*, 454
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. Mathematical statements, algorithms, and proofs have been translated into Lean 4, with
  minor typographical and pseudocode repairs documented in `## Formalization Notes`. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations live inside `namespace Papers.arxiv_2003_03394` and depend solely on
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or conditional conjecture hypotheses.

- **Formalized scope**:
  - Section 2 preliminaries: the two-dimensional barotropic vorticity / Charney–Hasegawa–Mima
    partial differential equation with $2\pi$-periodic boundary conditions and
    exact Rossby harmonic wave solutions to both its linearized and full nonlinear forms; resonant
    and quasi-resonant Rossby wavevector triads; the birational transformation
    between wavevector ratios $(k_1/k_3, l_1/k_3, l_3/k_3)$ and $(X, Y, D)$; exact resonance of both Kopp's $(t, u)$ parameterization and Hayat et al.'s
    $(a, b)$ auxiliary parameterization (–); and short Weierstrass /
    Mordell elliptic curves $E_p : y^2 \equiv x^3 + c \pmod p$ with
    their affine vs. projective $\mathbb{F}_p$-point counts and natural lexicographic ordering.
  - Section 3 encryption and decryption scheme: the total order $\lesssim$ on auxiliary-parameterized
    quasi-resonant triads (**Lemma 1**); dynamic $8 \times 8$ S-box construction on Mordell curves
    (`Algorithm 1`, ), equivalence to the naturally ordered affine curve for primes
    $p \equiv 2 \pmod 3$, guaranteed S-box bijectivity for $p \ge 257$ with $p \equiv 2 \pmod 3$,
    and verification of the leading `Table 1` (`p = 1607`) entries; quasi-resonant triad search and
    pre-sortedness on ascending arithmetic grids (`Algorithm 2`, ); pseudo-random
    byte generation (`Algorithm 3`, ), modular diffusion, S-box
    confusion, and exact invertibility of decryption; concrete worst-case
    operation bounds and the asymptotic complexity bound
    $\max\{\mathcal{O}(n_1 n_2 n_3), p^2\}$ (**Lemma 2**); and the worked $4 \times 4$ Lena
    subimage walkthrough (**Example 1**, `Tables 2–6` and round-trip decryption).
  - Section 4 mathematical security-metric properties: base-2 Shannon entropy non-negativity,
    upper bound $\le \log_2(\#N)$ with equality exclusively at the uniform distribution ($= 8$ bits
    on $256$ gray levels), Pearson correlation bounds in $[-1, 1]$, NPCR and UACI range bounds and exact uniform $8$-bit expectations ($255/256$ and $257/768$),
    and the $28$-bit ten-parameter key-space cardinality $2^{280} > 2^{128}$.
- **Empirical benchmark boundary**: Experimental evaluations over external image files from the
  USC-SIPI image database (`Figures 1–6`), numerical S-box criteria measurements (`Sections 4.1–4.2`),
  and empirical comparison tables (`Tables 8–11`) report numerical Matlab measurements rather than
  mathematical theorems and are outside formal theorem scope (in `Example 1`, `Tables 2–6`, the
  leading entries of $\zeta_{E_{293}}$, and exact round-trip decryption are verified formally, while
  the $16$ numerical lookup entries of `Table 7` are not enumerated individually).

## Module Overview

- `Papers/arxiv_2003_03394.lean`: Top-level umbrella exporting all modules of the formalization.
- `Papers/arxiv_2003_03394/Defs.lean`: Shared carriers (`WeierstrassCurve (ZMod p)`,
  `Matrix (Fin m) (Fin n) (ZMod 256)`, `PMF`), differential operators, wavevector triad structures,
  rational parameterizations, Mordell curve definitions, encryption/decryption primitives, and
  security-metric definitions.
- `Papers/arxiv_2003_03394/RossbyTriads.lean`: Exact Rossby wave solutions of the linearized and
  nonlinear Charney–Hasegawa–Mima PDE, birationality of the $(X, Y, D)$ transformation, and exact
  resonance of Kopp's and Hayat et al.'s rational triad parameterizations.
- `Papers/arxiv_2003_03394/MordellSBox.lean`: Mordell curve point counts over $\mathrm{ZMod}\ p$ for
  $p \equiv 2 \pmod 3$, natural lexicographic `LinearOrder`, `Algorithm 1` correctness and $p^2$
  step bound, and guaranteed S-box bijectivity (`Equiv.Perm (ZMod 256)`) for $p \ge 257$.
- `Papers/arxiv_2003_03394/Cryptosystem.lean`: **Lemma 1** (`LinearOrder` on `ParameterizedTriad`),
  `Algorithm 2` triad generation and pre-sortedness on ascending grids, exact encryption/decryption
  bijectivity, and **Lemma 2** concrete and `Asymptotics.IsBigO` complexity bounds.
- `Papers/arxiv_2003_03394/ExampleAndMetrics.lean`: End-to-end Mordell–triad encryption/decryption
  wiring, **Example 1** verification (`Tables 2–6`, leading $E_{293}$ S-box entries, and round-trip
  decryption), and mathematical properties of Shannon entropy, Pearson correlation, NPCR, UACI, and
  key space.
- `## Formalization Notes`: Collegial notes and compiling Lean counterexamples/repairs
  for minor sign, typesetting, affine-vs.-projective, and pseudocode loop-termination discrepancies
  in `arXiv:2003.03394v1`.
