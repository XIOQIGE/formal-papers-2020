# The Endomorphism Semiring of a Commutative Inverse Semigroup (`arXiv:2009.08179v1`)

Lean 4 formalization of M. K. Sen, S. K. Maity, and Sumanta Das, *The endomorphism semiring of a commutative inverse semigroup* (`arXiv:2009.08179v1`, 2020-09-17).

## Formalization Notes

The following four mathematical discrepancies were identified in `main.tex` (`arXiv:2009.08179v1`, 2020-09-17) during formalization. Each item is accompanied by a compiling counterexample on a genuine commutative inverse semigroup or monoid in [ExamplesAndErrata.lean](Papers/arxiv_2009_08179/ExamplesAndErrata.lean).

### 1. Example 2.4: Incomplete Endomorphism Enumeration and Separation Claim

- **Location**: `main.tex`, Example 2.4, lines 107–131.
- **Note**: For the direct product $G = (\mathbb{Z}_3, \cdot) \times (\{0, 1\}, \cdot)$ with four idempotents $E(G) = \{(\overline{0}, 0), (\overline{0}, 1), (\overline{1}, 0), (\overline{1}, 1)\}$, Example 2.4 lists nine endomorphisms $f_1, \dots, f_9$ as "all the nine endomorphisms of $G$" and states that any subset $A \subseteq \mathrm{End}(G)$ with $|A| \ge 2$ is separated by idempotents. However, $G$ admits additional endomorphisms beyond these nine—in fact $|\mathrm{End}(G)| = 35$ ($7$ semigroup homomorphisms $G \to (\mathbb{Z}_3, \cdot)$ times $5$ semigroup homomorphisms $G \to (\{0, 1\}, \cdot)$, comprising $12$ coordinatewise maps using the squaring endomorphism $x \mapsto x^2$ on $(\mathbb{Z}_3, \cdot)$ plus $23$ cross-coordinate maps such as $(x, y) \mapsto (\overline{y}, 0)$ embedding $\{0, 1\} \hookrightarrow \mathbb{Z}_3$), including $g(x, y) = (x^2, 0)$. Moreover, the two-element subset $\{f_7, g\}$ where $f_7(x, y) = (x, 0)$ is not separated by idempotents, since $x^2 = x$ for $x \in \{\overline{0}, \overline{1}\} \subset \mathbb{Z}_3$ whereas $g(\overline{2}, 0) = (\overline{1}, 0) \ne (\overline{2}, 0) = f_7(\overline{2}, 0)$.
- **Formalization & Counterexample**: `Ex24Semigroup.ex24End10_not_mem_listed` and `Ex24Semigroup.ex24_not_isSeparatedByIdempotents` in [ExamplesAndErrata.lean](Papers/arxiv_2009_08179/ExamplesAndErrata.lean).

### 2. Definition 2.9: Missing Diagonal in $\mathscr{R}_L$

- **Location**: `main.tex`, Definition 2.9, lines 164–170.
- **Note**: Definition 2.9 defines $f \mathrel{\mathscr{R}_L} g$ to hold iff both $\mathrm{ran}(f)$ and $\mathrm{ran}(g)$ are $\le_q$-lower bounded subsets of $G$, omitting the diagonal clause $f = g$. Without $f = g$, the relation fails to be reflexive whenever $G$ has no $\le_q$-lower bound (for instance on $G = (\mathbb{Z}, \min)$, where $a \le_q y \iff y \le_{\mathbb{Z}} a$, so $\mathrm{id}_G$ has no $\le_q$-lower bound).
- **Repair & Counterexample**: `conL` in [Defs.lean](Papers/arxiv_2009_08179/Defs.lean) includes the diagonal `f = g ∨ ...` (as in Ježek–Kepka–Maróti, *Semigroup Forum* 78 (2009), 21–26), making `conL` a congruence on `End(G)` for every commutative inverse semigroup `G`. `IntMinSemigroup.unrepairedConL_not_refl_intMin` in [ExamplesAndErrata.lean](Papers/arxiv_2009_08179/ExamplesAndErrata.lean) proves that the diagonal-free relation fails reflexivity at $\mathrm{id}_G$ on $(\mathbb{Z}, \min)$.

### 3. Section 3: Missing Hypothesis $|E(G)| \ge 2$ in Simplicity Results

- **Location**: `main.tex`, Theorem 3.1, Corollaries 3.2 and 3.3, and Theorem 3.4, lines 219–245.
- **Note**: Section 1 (line 61) defines a simple algebra to be nontrivial (having at least two elements) with only the identity and universal congruences. When $|E(G)| = 1$ (e.g. $G$ is a group or the trivial monoid), both $\mathbf{M}_G$ and $\mathbf{E}_{E(G)} = \mathrm{End}(E(G))$ have cardinality $1$ and are therefore not simple. Thus Theorem 3.1, Corollaries 3.2–3.3, and Theorem 3.4 require the hypothesis $|E(G)| \ge 2$ (`(AddInverseSemigroup.idempotents G).Nontrivial`), just as in Theorem 2.12 and Corollary 2.13.
- **Repair & Counterexample**: Theorems `isSimpleAlgebra_of_least_and_greatest`, `exists_least_and_greatest_of_isSimpleAlgebra`, `isSimpleAlgebra_idemSemigroupEnd_iff`, `isSimpleAlgebra_idemSemigroupEnd_iff_isLattice`, and `isSimpleAlgebra_monolithSubsemiring` in [MonolithAndSimplicity.lean](Papers/arxiv_2009_08179/MonolithAndSimplicity.lean) include `hE : (AddInverseSemigroup.idempotents G).Nontrivial`; `not_isSimpleAlgebra_monolithSubsemiring_unit` and `not_isSimpleAlgebra_idemSemigroupEnd_unit` in [ExamplesAndErrata.lean](Papers/arxiv_2009_08179/ExamplesAndErrata.lean) verify failure for $G = \{0\}$.

### 4. Lemma 4.2: Condition for $\tau_{0,\infty}$ to Be an Infinite Element in $\mathrm{End}_0(G)$

- **Location**: `main.tex`, Lemma 4.2, lines 265 and 322–336.
- **Note**: The final sentence of Lemma 4.2 states that if $(G, +, 0)$ has an absorbing element $\infty$, then $\tau_{0,\infty}$ is an infinite element in $\mathrm{End}_0(G)$, relying in lines 325–331 on the equivalence $x \le_q 0 \iff x = 0$. In a commutative inverse monoid, $x \le_q 0 \iff x + (-x) + 0 = 0 \iff x + (-x) = 0$, which characterizes elements $x$ in the maximal subgroup (unit group) $H_0$ of $0$, not $x = 0$. Whenever $H_0 \ne \{0\}$, any $u \in H_0 \setminus \{0\}$ has $\tau_{0,\infty}(u) = 0$, so $(\mathrm{id}_G + \tau_{0,\infty})(u) = u + 0 = u \ne 0 = \tau_{0,\infty}(u)$.
- **Repair & Counterexample**: `isInfiniteElem_zeroStepEnd_iff` in [MonoidHemiring.lean](Papers/arxiv_2009_08179/MonoidHemiring.lean) establishes the exact necessary and sufficient condition: $\tau_{0,\infty}$ is an infinite element of $\mathrm{End}_0(G)$ if and only if $\forall x \in G,\; x + (-x) = 0 \to x = 0$ (which holds in particular whenever $G$ is a semilattice monoid or whenever $\mathrm{End}_0(G)$ is separated by idempotents, as proved in `isInfiniteElem_zeroStepEnd_in_subsemiring` and used unconditionally in Theorem 4.6 and Corollary 4.7). `ZMod2WithTop.not_isInfiniteElem_zeroStepEnd_zmod2WithTop` in [ExamplesAndErrata.lean](Papers/arxiv_2009_08179/ExamplesAndErrata.lean) constructs the counterexample $G = \mathbb{Z}_2 \cup \{\infty\}$ (`ZMod2WithTop`).

## Source & Attribution

- **Title**: *The endomorphism semiring of a commutative inverse semigroup*
- **Author(s)**: M. K. Sen, S. K. Maity, Sumanta Das
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2009.08179v1 (`arXiv:2009.08179v1`); arXiv math.RA (2020-09-17)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 2, 3, and 4 of `main.tex` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Four minor mathematical oversights in `arXiv:2009.08179v1` are amended in the main statements and accompanied by compiling counterexamples on genuine commutative inverse semigroups/monoids; see `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2009_08179/Defs.lean](Papers/arxiv_2009_08179/Defs.lean): semigroup endomorphism semiring `SemigroupEnd G` (`End(G)`), natural quasi-order `QuasiLE` (`≤_q`), constant endomorphisms `constEnd` (`λ_a`), step endomorphisms `stepEnd` (`μ_{a,b,c}`), monolith subsemiring `monolithSubsemiring G` (`M_G`), idempotent separation `IsSeparatedByIdempotents`, and congruences `conI` (`R_I`), `conL` (`R_L`), and `monolithCon` (`R = R_I ⊓ R_L`).
- [Papers/arxiv_2009_08179/MonolithAndSimplicity.lean](Papers/arxiv_2009_08179/MonolithAndSimplicity.lean): non-triviality of `R_I` and `R_L` (Remarks 2.8 and 2.11), subdirect irreducibility and monolith characterization for subsemirings `E ⊆ End(G)` containing `M_G` (Theorem 2.12, Corollary 2.13), simplicity criteria for subsemirings of `End(E(G))` (Theorem 3.1, Corollaries 3.2 and 3.3), simplicity of `M_G` (Theorem 3.4), and right-ideal closure of `M_G` when `E(G)` is finite.
- [Papers/arxiv_2009_08179/MonoidHemiring.lean](Papers/arxiv_2009_08179/MonoidHemiring.lean): zero-fixing endomorphism hemiring `AddMonoid.End G` (`End_0(G)`), step endomorphisms `zeroStepEnd` (`τ_{a,b}`), subsemiring `zeroStepSubsemiring G` (`T_G`), finite-range ideal `finiteRangeIdeal G` (`R_G`), infinite elements `IsInfiniteElem` (Definition 4.1, Lemma 4.2), ideal criterion for `T_G` (Lemma 4.3), finiteness from ideal-simplicity (Theorem 4.4, Corollary 4.5), and congruence-simplicity for subsemirings of `End_0(G)` (Theorem 4.6, Corollary 4.7).
- [Papers/arxiv_2009_08179/ExamplesAndErrata.lean](Papers/arxiv_2009_08179/ExamplesAndErrata.lean): Example 2.4 (`(ℤ₃, ·) × ({0, 1}, ·)`), compiling counterexamples on genuine commutative inverse semigroups/monoids for the four formalization notes in `arXiv:2009.08179v1`, and a joint non-vacuity witness (`BoolSemilat`) simultaneously satisfying Theorems 2.12, 3.1, 3.4, and 4.6.

## Source Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2009_08179`.

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2: `End(G)`, `≤_q`, `λ_a`, `μ_{a,b,c}`, `M_G` | `SemigroupEnd`, `QuasiLE`, `constEnd`, `stepEnd`, `MemMonolith`, `monolithSubsemiring`, `mul_mem_monolithSubsemiring`, `mul_right_mem_monolithSubsemiring_of_finite` |
| Remark 2.2 | `quasiLE_iff_quasiLE_idem`, `stepEnd_idem`, `stepEnd_mul_stepEnd`, `memMonolith_apply_add_neg` |
| Definition 2.3 (separated by idempotents) | `IsSeparatedByIdempotents` |
| Example 2.4 (lines 107–131) | `Ex24Semigroup`, `Ex24Semigroup.mem_idempotents_iff`, `Ex24Semigroup.ex24End1`–`ex24End10`, `Ex24Semigroup.ex24End10_not_mem_listed`, `Ex24Semigroup.ex24_not_isSeparatedByIdempotents` |
| Remark 2.5 (`μ_{a,a,c} = λ_a`) | `stepEnd_self`, `constEnd_mem_monolithSubsemiring` |
| Definition 2.6 (`R_I`) & Theorem 2.7 | `conI`, `conI_constEnd` |
| Remark 2.8 (`R_I ≠ ε`) | `conI_ne_bot` |
| Definition 2.9 (`R_L`) & Theorem 2.10 | `conL`, `conL_constEnd`, `IntMinSemigroup.unrepairedConL_not_refl_intMin` |
| Remark 2.11 (`R_L ≠ ε`) | `conL_ne_bot` |
| Theorem 2.12 | `monolithCon`, `monolithCon_restrict_isMonolith`, `isSubdirectlyIrreducible_of_isSeparatedByIdempotents` |
| Corollary 2.13 | `monolithCon_isMonolith`, `isSubdirectlyIrreducible_semigroupEnd` |
| Section 3: `E_{E(G)} = End(E(G))` | `embedIdemEnd`, `embedIdemEnd_injective`, `idemSemigroupEnd` |
| Theorem 3.1 (i)–(ii) | `isSimpleAlgebra_of_least_and_greatest`, `exists_least_and_greatest_of_isSimpleAlgebra` |
| Corollary 3.2 & Corollary 3.3 | `isSimpleAlgebra_idemSemigroupEnd_iff`, `isSimpleAlgebra_idemSemigroupEnd_iff_isLattice` |
| Theorem 3.4 (`M_G` is simple) | `isSimpleAlgebra_monolithSubsemiring`, `not_isSimpleAlgebra_monolithSubsemiring_unit` |
| Section 4: `End_0(G)`, `τ_{a,b}`, `T_G`, `R_G` | `toSemigroupEnd`, `zeroStepEnd`, `zeroStepSubsemiring`, `finiteRangeIdeal`, `zeroStepSubsemiring_le_finiteRangeIdeal`, `finiteRangeIdeal_isTwoSidedIdeal` |
| Definition 4.1 (infinite element) | `IsInfiniteElem`, `IsInfiniteElem.unique` |
| Lemma 4.2 | `mul_zeroStepEnd`, `zeroStepEnd_mul_mul_zeroStepEnd`, `isInfiniteElem_zeroStepEnd_iff`, `isInfiniteElem_zeroStepEnd_in_subsemiring`, `ZMod2WithTop.not_isInfiniteElem_zeroStepEnd_zmod2WithTop` |
| Lemma 4.3 (`T_G` is an ideal) | `zeroStepSubsemiring_isTwoSidedIdeal`, `zeroStepSubsemiring_isTwoSidedIdeal_of_finite` |
| Theorem 4.4 & Corollary 4.5 | `IsIdealSimple`, `finite_of_isIdealSimple`, `finite_of_isIdealSimple_inter_zeroStep` |
| Theorem 4.6 & Corollary 4.7 | `isSimpleAlgebra_of_zeroStepSubsemiring_le`, `isSimpleAlgebra_addMonoidEnd` |
