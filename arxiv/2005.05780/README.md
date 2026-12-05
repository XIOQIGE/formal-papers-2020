# Formalization of `arXiv:2005.05780v1`

Lean 4 formalization of Molla Basir Ahamed, *"On uniqueness of two meromorphic functions sharing three sets with finite weights"* (`arXiv:2005.05780v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *On uniqueness of two meromorphic functions sharing three sets with finite weights*
- **Author(s)**: Molla Basir Ahamed
- **Copyright**: Copyright © 2020 Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.05780 (`arXiv:2005.05780v1`); arXiv math.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Every compiled mathematical definition, lemma, theorem, corollary, sharpness example, and note in `main.tex` (`arXiv:2005.05780v1`) is formalized inside `namespace Papers.arxiv_2005_05780` under standard Lean axioms, built on top of `Mathlib`'s complex value distribution library and general Nevanlinna theory modules in `PaperLib.Analysis.Nevanlinna` (`TruncatedCounting`, `WeightedDeficiency`, `MeromorphicSMT`, `HyperbolicLogDeriv`, `FourValue`, `Uniqueness`) and `PaperLib.Analysis.MeromorphicDifference.Valiron`.

For an integer $n \ge 3$ and nonzero complex constants $a, b, c \in \mathbb{C} \setminus \{0\}$ such that $P(z) = a z^n + b z^{n-1} + c$ is separable and

$$c \neq -\frac{b}{2n} (\delta_{a,b}^n)^{n-1}, \qquad \delta_{a,b}^n = \frac{b(1 - n)}{na},$$

the paper defines the three range sets in $\mathbb{C} \cup \{\infty\}$ (`WithTop ℂ`):

$$\mathcal{S}_1 = \{0, \delta_{a,b}^n\}, \qquad \mathcal{S}_2 = \{z \in \mathbb{C} : a z^n + b z^{n-1} + c = 0\}, \qquad \mathcal{S}_3 = \{\infty\}.$$

Theorem 1.1 (, formalized as `Papers.arxiv_2005_05780.theorem_1_2`) proves that if two non-codiscretely-constant meromorphic functions $f, g : \mathbb{C} \to \mathbb{C}$ share $(\mathcal{S}_1, 0)$, $(\mathcal{S}_2, n)$, and $(\mathcal{S}_3, n - 2)$ in the sense of Lahiri's weighted set sharing (`ValueDistribution.ShareSetWithWeight`), then $f$ and $g$ agree outside a discrete set (`f =ᶠ[codiscrete ℂ] g`). Setting $n = 3$ yields Corollary 1.1 (, formalized as `Papers.arxiv_2005_05780.corollary_1_2`).

## Formalization Notes

Several minor typographical and statement discrepancies in `main.tex` (`arXiv:2005.05780v1`) were repaired to match the intended proofs and verified alongside compiling Lean counterexamples in `Papers/arxiv_2005_05780/Examples.lean`:

1. **Theorem 1.1 (, `main.tex:146-148`) and Corollary 1.1 (, `main.tex:149-151`)**: Both compiled statements write $E_f(\mathcal{S}_2, n) = E_f(\mathcal{S}_2, n)$ and $E_f(\mathcal{S}_3, n - 2) = E_f(\mathcal{S}_3, n - 2)$ with $E_f$ repeated on the right-hand side instead of $E_g$. Taken literally, for $(a, b, c, n) = (1, 3, 1, 3)$, $f(z) = z$, and $g(z) = -2 - z$, all standing hypotheses hold and $f, g$ share $(\mathcal{S}_1, 0)$ while $f \not\equiv g$ (`Papers.arxiv_2005_05780.errata_theorem_1_2_literal_tautology_counterexample`). The formalized theorems `Papers.arxiv_2005_05780.theorem_1_2` and `Papers.arxiv_2005_05780.corollary_1_2` use `ShareSetWithWeight f g (S2 a b c n) n` and `ShareSetWithWeight f g S3 (n - 2)`, matching the proof at `main.tex:202`.
2. **Lemma 2.1 (, `main.tex:179-180`)**: The compiled statement starts both rational-function sums at index $1$ ($\sum_{i=1}^n a_i h^i / \sum_{j=1}^m b_j h^j$) and refers to an irreducible rational function "in $g$" instead of "in $h$". Starting both sums at $1$ forces a common factor $h$ whenever $n, m \ge 1$ so the polynomials are never coprime; for $(n, m) = (2, 1)$, $a_1 = a_2 = b_1 = 1$, and $h = \exp$, $(h + h^2)/h = 1 + h$ has characteristic $T(r, h) + O(1)$ rather than $2 T(r, h) + S(r, h)$ (`Papers.arxiv_2005_05780.errata_lem2_1_index_one_counterexample`). `Papers.arxiv_2005_05780.lem2_1` indexes `0..n` and `0..m` with `IsCoprime` numerator and denominator polynomials in `h` (alongside `Papers.arxiv_2005_05780.valiron_mohonko_poly`).
3. **Lemma 2.3 (, `main.tex:186-191`)**: The compiled statement omits $E_f(\mathcal{S}_1, 0) = E_g(\mathcal{S}_1, 0)$ (and $b \neq 0$) while the proof invokes $E_f(\mathcal{S}_1, 0) = E_g(\mathcal{S}_1, 0)$ at `main.tex:190` to deduce $\Psi(z_0) = 0$. Without $E_f(\mathcal{S}_1, 0) = E_g(\mathcal{S}_1, 0)$, the entire functions $f(z) = 3 + e^z$ and $g(z) = 3 - 15 e^{-z}$ with $(a, b, c, n) = (1, -7, 36, 3)$ satisfy all remaining hypotheses and $\Psi \equiv 4 \not\equiv 0$ while violating the stated counting bound (`Papers.arxiv_2005_05780.errata_lem2_3_missing_S1_counterexample`). `Papers.arxiv_2005_05780.lem2_3` includes `(hb : b ≠ 0)` and `(hshare1 : ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0)`, matching `main.tex:190` and `main.tex:204`.
4. **Proof of Theorem 1.1, Subcase 2.2.2.1 (`(3.12)`–`(3.15)`, `main.tex:219-221`)**: Evaluating `(3.8)` at $f(z_0) = \delta_{a,b}^n$ and $g(z_0) = 0$ gives $\mathcal{A} = c / P(\delta_{a,b}^n)$ rather than $P(\delta_{a,b}^n)/c$ in `(3.12)`, `(3.13)` omits the exponent $n - 1$ on $b(\delta_{a,b}^n)^{n-1}$, and $P(X) - c/\mathcal{A} = P(X) - P(\delta_{a,b}^n)$ has $\delta_{a,b}^n$ as a double root rather than $n$ distinct roots (`Papers.arxiv_2005_05780.errata_subcase_2221_algebraic_typos`). `Papers.arxiv_2005_05780.theorem_1_2_subcase2221` rearranges `(3.8)` on the $g$-side to $\mathcal{A}\, f^{n-1}(a f + b) = a g^n + b g^{n-1} + c(1 - \mathcal{A})$, proves separability of the dual polynomial (`Papers.arxiv_2005_05780.separable_polyP_mul_one_sub`), and applies Nevanlinna's Second Main Theorem to $g$ to complete the contradiction.
5. **Example 1.1 (`main.tex:155-157`)**: The compiled example lists the root set $\mathcal{S}_2 = \{z : z^3 + 3z^2 - 2 = 0\}$ as $\{-1, -1-\sqrt{3}, -1-\sqrt{3}\}$, repeating $-1-\sqrt{3}$ twice instead of $-1+\sqrt{3}$ and $-1-\sqrt{3}$. `Papers.arxiv_2005_05780.example_1_1` establishes `S2 1 3 (-2) 3 = {-1, -1 + √3, -1 - √3}`, and `Papers.arxiv_2005_05780.errata_example_1_roots` verifies distinctness of the third root.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2005_05780.lean` | Root umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2005_05780/formalization.yaml` | `v0.4` formalization provenance and CC BY 4.0 license metadata manifest. |
| `Papers/arxiv_2005_05780/Defs.lean` | Critical point `deltaParam`, polynomial `polyP`, quadratic quotient `polyQDelta`, target sets `S1`, `S2`, `S3`, `S2Finset`, auxiliary functions `auxF`, `auxH`, `auxPsi` (`(2.1)`, `(2.2)`, `(2.3)`), multiplicity and weighted-sharing bridges, and the Case 1 counting inequality `half_filtered_le_one_add_reduced_ge_two_add_two_mul_ge_succ_le`. |
| `Papers/arxiv_2005_05780/Lemmas.lean` | Section 2 lemmas (`valiron_mohonko_poly`, `lem2_1`–`lem2_5`) and the Case 1 Second Main Theorem contradiction (`theorem_1_2_case1_contra`). |
| `Papers/arxiv_2005_05780/Case2.lean` | Case 2 integration to the algebraic relation `A P(f) = P(g)` (`theorem_1_2_case2_alg_relation`), the `S1` sharing dichotomy (`case2_S1_dichotomy`), and Subcase 2.1 (`theorem_1_2_subcase21`). |
| `Papers/arxiv_2005_05780/MainTheorem.lean` | Subcases 2.2.1, 2.2.2.1, 2.2.2.2, 2.2.3, full Subcase 2.2 (`theorem_1_2_subcase22`), Theorem 1.1 (`theorem_1_2`), Corollary 1.1 (`corollary_1_2`), and intended-domain non-vacuity witness (`theorem_1_2_nonvacuous`). |
| `Papers/arxiv_2005_05780/Examples.lean` | Reflection sharing principle (`shareSetWithWeight_add_two_mul_neg_of_symm`), Section 1 sharpness examples (`example_1_1`–`example_1_5`), infinite family (`note_1_4`), and compiling counterexamples for the source notes above. |
