# `arxiv-2010.15543` — *The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$*

Lean 4 formalization of *The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* by
Massimiliano Sala and Daniele Taufer (`arXiv:2010.15543`).

All definitions, lemmas, propositions, theorems, corollaries, remarks, examples, and source-errata
counterexamples and sharp repairs are formalized strictly inside `namespace Papers.arxiv_2010_15543`
and proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Six
minor source discrepancies in the preprint (on Lemma 4, Definition 7 / Lemma 10, the torsor
exponent remark, Corollary 15 / Proposition 16 / Theorem 17 at $p \in \{3, 5\}$, Remark 19's
swapped coefficients, and Proposition 21's missing elementary-abelian hypothesis) are documented
with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The group structure of elliptic curves over Z/NZ*
- **Author(s)**: Massimiliano Sala, Daniele Taufer
- **Copyright**: Copyright © 2020 Massimiliano Sala, Daniele Taufer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.15543 (`arXiv:2010.15543`); DOI: https://doi.org/10.1515/jmc-2023-0025; J. Math. Cryptol., vol. 18, No. 1, 2024 (Rank #140)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Modules

- [`Papers/arxiv_2010_15543.lean`](Papers/arxiv_2010_15543/) — Umbrella entry point importing all
  ten modules below.
- [`StrongRank.lean`](Papers/arxiv_2010_15543/StrongRank.lean) — Primitivity (`Module.IsUnimodular`, `IsPrimitiveEntries`),
  Hasse trace bound, minor ideals `Matrix.minorIdeal`, strong rank `strongRank`, Lemma 4
  ( with counterexamples and sharp repair `strongRank_eq_one_tfae`), projective
  $n$-space `ProjectiveSpace`, Condition 6 (`HasRankOneColumnCombination`), and Lemma 8 for local rings and $\mathbb{Z}/N\mathbb{Z}$.
- [`EllipticCurveRing.lean`](Papers/arxiv_2010_15543/EllipticCurveRing.lean) — Short Weierstrass curves `shortCurve`,
  `paperDiscriminant`, sharp ellipticity criterion `isElliptic_shortCurve_iff`, projective
  $R$-points `RingPoint W`, Bosma–Lenstra `(S, T)` addition laws, `AddCommGroup (RingPoint W)`,
  functorial homomorphisms `RingPoint.mapAddMonoidHom`, and field equivalence
  `RingPoint.toAffineAddEquiv` (Subsection 2.3).
- [`RingSplitting.lean`](Papers/arxiv_2010_15543/RingSplitting.lean) — Product-ring splitting (Remark at lines 803–810),
  Chinese Remainder Theorem splitting `washington_split_addEquiv` and `zmod_primeFactors_addEquiv`
  (Proposition 9, ), and characteristic-$2$ counterexamples over
  $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$.
- [`FiniteFieldRank.lean`](Papers/arxiv_2010_15543/FiniteFieldRank.lean) — Finite abelian group rank `addGroupRank` and
  $p$-group additivity, Definition 20 (`hassePrimeSet`, `hassePrimeCount`), Hasse-interval
  divisibility trichotomy, finite-field elliptic curve rank bound $\le 2$, exponent-$p$ trichotomy,
  Washington's Proposition 4.16, and concrete witnesses for $p = 5, 11, 13$.
- [`InfinityParametrization.lean`](Papers/arxiv_2010_15543/InfinityParametrization.lean) — Reduction modulo $p$
  (`zmodProj`, `zmodProjToAffine`), prescribed representatives on $E^a$ and $E^\infty$, and the
  recursive integer polynomial `infPoly` parametrizing $E^\infty$ together with its modulo-$p^{10}$
  and modulo-$p^{11}$ expansions (Proposition 11, ).
- [`InfinityGroup.lean`](Papers/arxiv_2010_15543/InfinityGroup.lean) — Finiteness, Hensel lifting surjectivity, exact
  fiber size $p^{e-1}$ (Lemma 10, , plus $\mathbb{Z}/4\mathbb{Z}$
  counterexample), truncated $p$-adic valuation `zmodVal`, first-order addition approximation
  `infPoint_add_congr` (Proposition 13, ), cyclicity and short exact sequence
  `structure_shortExact` (Theorem 14, ), and sharp
  $\mathbb{Z}/p^{e-1}\mathbb{Z}$-torsor structure.
- [`LocalRingCounterexample.lean`](Papers/arxiv_2010_15543/LocalRingCounterexample.lean) — Local ring
  $R = \mathbb{F}_5[x]/(x^4)$, exact isomorphism
  $E_{A,B}^\infty(R) \simeq (\mathbb{Z}/5\mathbb{Z})^3$ (`f5TruncInfAddEquiv`), disproof of the
  full-group claim on $E_{1,2}(R)$, and verification of all three generators and direct-sum
  decomposition $E_{2,1}(R) \simeq \mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus
  \mathbb{Z}/35\mathbb{Z}$ (Remark 19).
- [`Classification.lean`](Papers/arxiv_2010_15543/Classification.lean) — Non-anomalous splitting (Corollary 15,
  ), explicit homomorphism and isomorphism $\Phi$ for $1 \le e \le 5$
  (Proposition 16, ), anomalous and $q = 2p$ dichotomies with concrete
  $\mathbb{Z}/13^2\mathbb{Z}$ witnesses (`e_7_3_zmod169_cyclic`, `e_1_6_zmod169_split`),
  classification over $\mathbb{Z}/N\mathbb{Z}$ (Theorem 17, ), and
  $E_{3,5}(\mathbb{Z}/25\mathbb{Z})$ counterexamples.
- [`PGroupRank.lean`](Papers/arxiv_2010_15543/PGroupRank.lean) — The $\chi_p$ indicator (`chiCurve`), prime-factor rank
  decomposition for $p$-groups, sharp rank bound $\mathcal{H}_p + \chi_p + 1$ for elementary
  abelian $p$-groups (Proposition 21, ), $p = 5$ counterexample
  (`prop_specialRk_counterexample_p5`) for general $p$-groups, and sharpness witnesses at $p = 11$
  and $p = 13$ (Examples 22 and 23).
- [`AnomalousAttack.lean`](Papers/arxiv_2010_15543/AnomalousAttack.lean) — Surjective homomorphism $\Theta$ with kernel
  $\langle (p:1:\mathsf{f}(p)) \rangle$ (Proposition 24, ), anomalous
  ECDLP isomorphism $\Theta \circ \pi^{-1}$ and discrete-logarithm recovery formula (Corollary 25,
  ), algebraic Hensel-lift formula, arithmetic checks for the 160-bit parameters
  of Example 26, and a concrete joint non-vacuity witness on
  $E_{7,3}(\mathbb{Z}/13^2\mathbb{Z}) \twoheadrightarrow E_{7,3}(\mathbb{F}_{13})$.

## Verification

Every module builds cleanly with zero `sorry`s and depends solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2010_15543'
lake exe axioms --module 'Papers.arxiv_2010_15543'
```

## Formalization Notes

Reference source: Massimiliano Sala and Daniele Taufer, *The group structure of elliptic curves over
$\mathbb{Z}/N\mathbb{Z}$*, `arXiv:2010.15543` (`main.tex`; published
in *J. Math. Cryptol.*, vol. 18, No. 1, 2024, DOI `10.1515/jmc-2023-0025`).

All counterexamples and sharp repairs below are formally proved in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Strong Rank Characterization over General Commutative Rings

- **Location**: Lemma 4 (, `main.tex` lines 316–323,
  proof lines 340–347).
- **Discrepancy**: The lemma states that for any matrix $A \in M_{n,m}(R)$ with primitive entries
  over a commutative ring $R$, conditions (i) $\operatorname{rk}(A) = 1$, (ii) all $2 \times 2$
  minors of $A$ vanish, and (iii) all primitive $R$-linear combinations of columns of $A$ agree up
  to $R^*$-multiples are equivalent. The proof of (iii) $\Rightarrow$ (i) treats each column of $A$
  as primitive, which need not hold in general:
  1. Over the nontrivial integral domain $R = \mathbb{R}[X_0, X_1, X_2]$, the $2 \times 2$ matrix
     $A = \begin{pmatrix} X_0 & X_1 \\ X_2 & 1 - X_0 \end{pmatrix}$ has primitive entries
     ($X_0 + (1 - X_0) = 1$) and admits no primitive column combination (by an intermediate-value
     obstruction along the curve $(\cos^2 t, \cos t \sin t, \cos t \sin t)$), making (iii)
     vacuously true while its $2 \times 2$ determinant $X_0(1 - X_0) - X_1 X_2$ is nonzero and
     $\mathrm{rk}(A) \neq 1$.
  2. In the degenerate zero-ring edge case (a subsingleton ring such as $\mathbb{Z}/1\mathbb{Z}$),
     $I_1(A) = (0)$, so $\mathrm{rk}(A) = 0 \neq 1$ while (ii) and (iii) hold trivially.
- **Formal counterexamples**:
  - `Papers.arxiv_2010_15543.not_strongRank_eq_one_of_vacuous_colComb_counterexample`
  - `Papers.arxiv_2010_15543.not_strongRank_eq_one_of_subsingleton_counterexample`
- **Sharp repair**: Assuming `[Nontrivial R]` and that at least one primitive column combination
  exists (which holds unconditionally for every primitive-entry matrix over $\mathbb{Z}/N\mathbb{Z}$
  with $N \ge 2$ by Lemma 8), (i) $\Leftrightarrow$ (ii) $\Leftrightarrow$ (iii) holds verbatim:
  - `Papers.arxiv_2010_15543.strongRank_eq_one_tfae`
  - `Papers.arxiv_2010_15543.zmod_strongRank_eq_one_tfae`

---

### 2. Missing Factor of $16$ (Invertibility of $2$) in the Short Weierstrass Discriminant

- **Location**: Definition 7 (`main.tex` lines 378–383) and Lemma 10
  (, `main.tex` lines 486–504).
- **Discrepancy**: Definition 7 defines a short Weierstrass curve $E_{A,B}(R)$ to be elliptic under
  the condition $\Delta_{A,B} = -(4A^3 + 27B^2) \in R^*$, omitting the factor $16$ of the full
  Weierstrass discriminant $\Delta = -16(4A^3 + 27B^2)$. When $2 \notin R^*$, the short Weierstrass
  model is singular in characteristic $2$:
  1. Over $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$, $E_{0,1}$ satisfies
     $-(4 \cdot 0^3 + 27 \cdot 1^2) = -27 \in R^*$, yet both Bosma–Lenstra addition laws
     $(S_1, S_2, S_3)$ and $(T_1, T_2, T_3)$ vanish identically at $(0:1:1) + (0:1:1)$.
  2. For the reduction map $\pi : E_{0,1}(\mathbb{Z}/4\mathbb{Z}) \to E_{0,1}(\mathbb{Z}/2\mathbb{Z})$,
     the fiber over $(0:1:1)$ has cardinality $4 \neq 2^{2-1} = 2$, violating Lemma 10.
- **Formal counterexamples**:
  - `Papers.arxiv_2010_15543.bosmaLenstra_char_two_zmod2_counterexample`
  - `Papers.arxiv_2010_15543.bosmaLenstra_char_two_zmod4_counterexample`
  - `Papers.arxiv_2010_15543.zmod4_fiber_counterexample`
- **Sharp repair**: Requiring full Weierstrass ellipticity `W.IsElliptic`, equivalently
  `IsUnit (2 : R) ∧ IsUnit (paperDiscriminant A B)` (`Papers.arxiv_2010_15543.isElliptic_shortCurve_iff`),
  ensures that the Bosma–Lenstra laws define an `AddCommGroup` structure and every reduction fiber
  over $\mathbb{Z}/p^e\mathbb{Z} \to \mathbb{F}_p$ has exact cardinality $p^{e-1}$
  (`Papers.arxiv_2010_15543.natCard_preimage_zmodProj`).

---

### 3. Torsor Group Exponent for the Infinity Subgroup

- **Location**: `main.tex` lines 151, 208, and 687.
- **Discrepancy**: The text states that $E^\infty_{A,B}(\mathbb{Z}/p^e\mathbb{Z})$ is a
  $\mathbb{Z}/p^e\mathbb{Z}$-torsor. Since $|E^\infty_{A,B}(\mathbb{Z}/p^e\mathbb{Z})| = p^{e-1}
  < p^e$ for every prime $p$ and $e \ge 1$, no `AddTorsor (ZMod (p ^ e))` structure can exist on
  $E^\infty_{A,B}(\mathbb{Z}/p^e\mathbb{Z})$.
- **Formal disproof**:
  - `Papers.arxiv_2010_15543.infinityPoints_isEmpty_addTorsor_zmodPow`
- **Sharp repair**: $E^\infty_{A,B}(\mathbb{Z}/p^e\mathbb{Z})$ is a canonical
  $\mathbb{Z}/p^{e-1}\mathbb{Z}$-torsor:
  - `Papers.arxiv_2010_15543.infinityPoints_nonempty_addTorsor`

---

### 4. Non-Anomalous Criterion $|E_{A,B}(\mathbb{F}_p)| \neq p$ at $p \in \{3, 5\}$

- **Location**: Corollary 15 (, `main.tex`
  lines 690–713), Proposition 16 (, `main.tex` lines 717–755), and
  Theorem 17 (, `main.tex` lines 777–801).
- **Discrepancy**: The proofs of Corollary 15 (line 698) and Proposition 16 (line 754) assert that
  since $q = |E_{A,B}(\mathbb{F}_p)|$ lies in the Hasse interval $[p+1-2\sqrt{p}, p+1+2\sqrt{p}]$,
  $q \neq p$ implies $\gcd(p, q) = 1$. For $p \in \{3, 5\}$, however, $q = 2p$ still lies inside the
  Hasse interval (`Papers.arxiv_2010_15543.prime_dvd_card_point_zmod_iff`). Specifically, for
  $E_{3,5}(\mathbb{Z}/25\mathbb{Z})$ ($p = 5$, $e = 2$), the curve is elliptic and
  $|E_{3,5}(\mathbb{F}_5)| = 10 \neq 5$, yet:
  1. The point $P = (1:3:1) \in E_{3,5}(\mathbb{Z}/25\mathbb{Z})$ satisfies
     $10 \cdot P = (20:1:0) \neq 0$, whereas every element of $E_{3,5}(\mathbb{F}_5) \oplus
     \mathbb{Z}/5\mathbb{Z}$ is killed by $10$; hence
     $E_{3,5}(\mathbb{Z}/25\mathbb{Z}) \not\simeq E_{3,5}(\mathbb{F}_5) \oplus \mathbb{Z}/5\mathbb{Z}$,
     refuting the literal conclusions of Corollary 15 and Theorem 17 at $p = 5$.
  2. The explicit homomorphism $\Phi : E_{3,5}(\mathbb{Z}/25\mathbb{Z}) \to E_{3,5}(\mathbb{F}_5)
     \oplus \mathbb{Z}/5\mathbb{Z}$ of Proposition 16 maps the nonzero infinity generator
     $(5:1:0)$ to $(0, 0)$ since $10 \cdot (5:1:0) = 0$, so $\Phi$ is not injective.
- **Formal counterexamples**:
  - `Papers.arxiv_2010_15543.cor_structure_e35_zmod25_counterexample`
  - `Papers.arxiv_2010_15543.cor_structure_e35_zmod25_toAffine_counterexample`
  - `Papers.arxiv_2010_15543.explicitPhi_e35_zmod25_not_injective`
  - `Papers.arxiv_2010_15543.explicitPhiToAffine_e35_zmod25_not_injective`
- **Sharp repair**: Replacing $|E_{A,B}(\mathbb{F}_p)| \neq p$ by $\gcd(p, |E_{A,B}(\mathbb{F}_p)|)
  = 1$ (which is equivalent to $|E_{A,B}(\mathbb{F}_p)| \neq p$ for all primes $p \ge 7$) restores
  Corollary 15 and Proposition 16, and adding the $q = 2p$ ($p \in \{3, 5\}$) dichotomy
  $E_{A,B}(\mathbb{Z}/p^e\mathbb{Z}) \simeq \mathbb{Z}/2\mathbb{Z} \oplus G_p$ with
  $G_p \in \{\mathbb{Z}/p^e\mathbb{Z}, \mathbb{F}_p \oplus \mathbb{Z}/p^{e-1}\mathbb{Z}\}$
  completes Theorem 17 for all $N \ge 1$:
  - `Papers.arxiv_2010_15543.nonAnomalous_addEquiv`,
    `Papers.arxiv_2010_15543.nonAnomalous_addEquiv_of_seven_le`
  - `Papers.arxiv_2010_15543.explicitPhiAddEquiv`,
    `Papers.arxiv_2010_15543.explicitPhi_bijective_of_seven_le`
  - `Papers.arxiv_2010_15543.two_mul_prime_structure`,
    `Papers.arxiv_2010_15543.classification_zmod`,
    `Papers.arxiv_2010_15543.classification_zmod_of_seven_le`

---

### 5. Swapped Coefficients $(A, B) = (1, 2)$ vs. $(2, 1)$ in Remark 19 over $\mathbb{F}_5[x]/(x^4)$

- **Location**: Remark 19 (`main.tex` lines 812–826).
- **Discrepancy**: Over $R = \mathbb{F}_5[x]/(x^4)$, the remark states the curve as $E_{1,2}(R)$
  ($A = 1, B = 2$), while listing three generators and the group structure
  $\mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/35\mathbb{Z}$ that
  actually belong to the swapped curve $E_{2,1}(R)$ ($A = 2, B = 1$):
  1. Over $\mathbb{F}_5$, $|E_{1,2}(\mathbb{F}_5)| = 4$, so $|E_{1,2}(R)| = 125 \cdot 4 = 500 \neq
     875 = |\mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/35\mathbb{Z}|$.
  2. The third listed generator
     $P_3 = (\varepsilon^3 + \varepsilon + 3 : \varepsilon^3 + 3\varepsilon^2 + 4\varepsilon + 3 : 1)$
     does not satisfy the Weierstrass equation of $E_{1,2}(R)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2010_15543.natCard_e12_f5`, `Papers.arxiv_2010_15543.natCard_e12_f5Trunc`
  - `Papers.arxiv_2010_15543.e12_f5Trunc_not_addEquiv_paper_group`
  - `Papers.arxiv_2010_15543.paper_P3_not_on_e12_f5Trunc`
- **Sharp repair**: The infinity-part claim $E_{A,B}^\infty(R) \simeq (\mathbb{Z}/5\mathbb{Z})^{\oplus 3}$
  holds for every elliptic short Weierstrass curve over $R$, including $E_{1,2}(R)$
  (`Papers.arxiv_2010_15543.f5TruncInfAddEquiv`, `Papers.arxiv_2010_15543.e12_f5Trunc_inf_addEquiv`),
  and all three listed generators together with the full direct-sum decomposition
  $E_{2,1}(R) \simeq \mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus
  \mathbb{Z}/35\mathbb{Z}$ hold verbatim for $E_{2,1}(R)$:
  - `Papers.arxiv_2010_15543.e21_f5Trunc_addEquiv`,
    `Papers.arxiv_2010_15543.e21_f5Trunc_inf_addEquiv`

---

### 6. Missing Elementary-Abelian (Exponent-$p$) Hypothesis in Proposition 21

- **Location**: Proposition 21 (, `main.tex`
  lines 879–931, proof line 914).
- **Discrepancy**: Proposition 21 states that for any prime $p \ge 5$, integer $N \ge 2$, and
  elliptic curve $E = E_{A,B}(\mathbb{Z}/N\mathbb{Z})$ whose point group is a $p$-group,
  $\operatorname{rk}(E) \le \mathcal{H}_p + \chi_p + 1$. Its proof (line 914) asserts that a
  finite-field elliptic curve $E_{A,B}(\mathbb{F}_q)$ of rank $\le 2$ is a $p$-group only if
  $E_{A,B}(\mathbb{F}_q) \simeq \mathbb{F}_p$ or $\mathbb{F}_p \oplus \mathbb{F}_p$. This overlooks
  $p$-groups of exponent $p^k$ ($k \ge 2$), such as cyclic groups of order $p^2$, which occur at
  primes $q$ outside the Hasse interval of $p$. Specifically, for $p = 5$ and
  $N = 40302325 = 5^2 \cdot 7 \cdot 17 \cdot 19 \cdot 23 \cdot 31$, the elliptic curve
  $E_{34100403, 14547877}(\mathbb{Z}/40302325\mathbb{Z})$ is a finite abelian $5$-group with
  $\mathcal{H}_5 + \chi_5 + 1 = 4 + 2 + 1 = 7$, yet its rank is at least $8 > 7$ (with factors of
  order $25$ at $q \in \{17, 19, 23\}$ alongside $q = 5^2, 7, 31$).
- **Formal counterexamples**:
  - `Papers.arxiv_2010_15543.prop_specialRk_counterexample_p5`
  - `Papers.arxiv_2010_15543.not_prop_specialRk_general_pGroup`
- **Sharp repair**: Assuming that $E_{A,B}(\mathbb{Z}/N\mathbb{Z})$ is an elementary abelian
  $p$-group ($\forall P, p \cdot P = 0$, the setting of Examples 22 and 23), the bound
  $\operatorname{rk}(E) \le \mathcal{H}_p + \chi_p + 1$ holds sharply:
  - `Papers.arxiv_2010_15543.rank_le_of_elementary_pGroup`
  - `Papers.arxiv_2010_15543.rank_eq_sum_primeFactors_of_isPGroup` (general $p$-group prime-factor
    rank formula)
