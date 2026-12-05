# Formalization of `arXiv:2012.13855`

Lean 4 formalization of Rakesh Barai and Anuradha S. Garge, *Trace and discriminant criteria for a
matrix to be a sum of sixth and eighth powers of matrices* (`arXiv:2012.13855`).

## Formalization Notes

The notes below record compiled statement-level discrepancies identified while formalizing Rakesh Barai
and Anuradha S. Garge, *Trace and discriminant criteria for a matrix to be a sum of sixth and
eighth powers of matrices* (`arXiv:2012.13855`, `main.tex`). Each
item is accompanied by a compiling counterexample proved under standard Lean axioms in
`Papers/arxiv_2012_13855/ErrataWitnesses.lean` and by the amended statement used in the
formalization.

### 1. Missing matrix-size bound $n \ge 2$ in Theorem  (`main.tex:136-141`)

- **Compiled statement**: Theorem  states the trace criteria for
  $k \in \{2, 3, 4, 5, 7\}$ for a matrix $M \in M_n(R)$ without specifying $n \ge 2$.
- **Note**: At $n = 1$, the stated trace conditions do not imply that $M \in M_1(R)$ is a
  sum of $k$-th powers for any $k \in \{2, 3, 4, 5, 7\}$:
  - for $k = 2, 4$, $M = (-1) \in M_1(\mathbb{Z})$ satisfies $\mathrm{Tr}\,M = 1^2 + 2(-1) =
    1^4 + 2 \cdot 1^2 + 4(-1)$, yet every sum of even powers in $\mathbb{Z}$ is nonnegative;
  - for $k = 3$, $M = (\omega) \in M_1(\mathbb{F}_4)$ satisfies $\mathrm{Tr}\,M = 0^3 + 3\omega$
    (since $3 = 1$ in $\mathbb{F}_4$), yet every cube in $\mathbb{F}_4$ lies in $\mathbb{F}_2$;
  - for $k = 5$, any $\alpha \in \mathbb{F}_{16} \setminus \mathbb{F}_4$ gives $M = (\alpha)$ with
    $\mathrm{Tr}\,M = 0^5 + 5\alpha$, yet sums of fifth powers in $\mathbb{F}_{16}$ satisfy
    $x^4 = x$;
  - for $k = 7$, any $\alpha \in \mathbb{F}_8 \setminus \mathbb{F}_2$ gives $M = (\alpha)$ with
    $\mathrm{Tr}\,M = 0^7 + 7\alpha$, yet sums of seventh powers in $\mathbb{F}_8$ satisfy
    $x^2 = x$.
- **Counterexample theorem**: `Papers.arxiv_2012_13855.erratum_trace_criteria_23457_fin_one`.
- **Formalization**: Add the explicit hypothesis $n \ge 2$ (`hn : 2 ≤ n`), formalized as
  `Papers.arxiv_2012_13855.katre_garge_trace_criteria_23457`.

### 2. Missing matrix-size bound $n \ge 2$ in Theorem  (`main.tex:143-147`)

- **Compiled statement**: Theorem  states the discriminant criteria for
  $k \in \{2, 3, 4, 5, 7\}$ for "every matrix over $\mathcal{O}$" without specifying $n \ge 2$.
- **Note**: At $n = 1$, coprimality with $\mathrm{disc}(\mathcal{O})$ does not suffice:
  - for $k = 2, 4$, the maximal order $\mathcal{O} = \mathbb{Z}$ of $\mathbb{Q}$ has
    $\mathrm{disc}(\mathcal{O}) = 1$ (coprime to $2$), yet $(-1) \in M_1(\mathbb{Z})$ is not a sum
    of squares or fourth powers;
  - for $k = 3$, the order $\mathcal{O} = \mathbb{Z}[(1 + \sqrt{5})/2]$ of $\mathbb{Q}(\sqrt{5})$
    has $\mathrm{disc}(\mathcal{O}) = 5$ (coprime to $3$), yet $(\omega) \in M_1(\mathcal{O})$ is
    not a sum of cubes since its image in $\mathcal{O}/2\mathcal{O} \cong \mathbb{F}_4$ has
    nonzero $\omega$-coordinate while every sum of cubes in $\mathbb{F}_4$ lies in $\mathbb{F}_2$.
- **Counterexample theorem**: `Papers.arxiv_2012_13855.erratum_discr_criteria_23457_fin_one`.
- **Formalization**: Add the explicit hypothesis $n \ge 2$ (`hn : 2 ≤ n`), formalized as
  `Papers.arxiv_2012_13855.katre_garge_discr_criteria_23457`.

### 3. Overstated converse in the first lemma of Section 3 (`main.tex:220-232`)

- **Compiled statement**: The opening unlabelled lemma of Section 3 states that for
  $M \in M_2(R)$, $M = B^6$ for some $B \in M_2(R)$ if and only if there exist $t, \delta \in R$
  such that $\mathrm{Tr}\,M = t^6 - 6t^4\delta + 9t^2\delta^2 - 2\delta^3$.
- **Note**: The converse proof (`main.tex:229-231`) constructs
  $B = \begin{pmatrix} t & \delta \\ -1 & 0 \end{pmatrix}$ satisfying
  $\mathrm{Tr}\,M = \mathrm{Tr}(B^6)$, rather than $M = B^6$. The stronger matrix-equality
  converse is false: $M = \mathrm{diag}(2, 0) \in M_2(\mathbb{Z})$ has
  $\mathrm{Tr}\,M = 2 = 0^6 - 6 \cdot 0^4(-1) + 9 \cdot 0^2(-1)^2 - 2(-1)^3$, yet no
  $B \in M_2(\mathbb{Z})$ satisfies $M = B^6$ (since $\det M = 0$ forces $\det B = 0$, hence
  $B^2 = (\mathrm{Tr}\,B) B$, $B^6 = (\mathrm{Tr}\,B)^5 B$, and $(\mathrm{Tr}\,B)^6 = 2$, which
  has no integer solution).
- **Counterexample theorem**: `Papers.arxiv_2012_13855.erratum_sixth_pow_fin_two_converse`.
- **Formalization**: Formalize both the true forward implication
  `Papers.arxiv_2012_13855.exists_trace_eq_sixth_poly_of_eq_pow_six` and the exact trace
  equivalence `Papers.arxiv_2012_13855.exists_trace_pow_six_eq_trace_iff`, which is what the
  downstream proofs in Section 3 use.

### 4. Missing matrix-size bound $n \ge 2$ in the Section 5 eighth-power discriminant theorem (`main.tex:473-476`)

- **Compiled statement**: The second unlabelled theorem of Section 5 states that for an order
  $\mathcal{O}$ in a number field, every matrix over $\mathcal{O}$ is a sum of eighth powers in
  $M_n(\mathcal{O})$ if and only if $(2, \mathrm{disc}(\mathcal{O})) = 1$, without stating
  $n \ge 2$ (which is explicitly stated in the Introduction main theorem and in Theorem
  ).
- **Note**: At $n = 1$, the maximal order $\mathcal{O} = \mathbb{Z}$ of $\mathbb{Q}$ has
  $(2, \mathrm{disc}(\mathcal{O})) = (2, 1) = 1$, yet $(-1) \in M_1(\mathbb{Z})$ is not a sum of
  eighth powers.
- **Counterexample theorem**: `Papers.arxiv_2012_13855.erratum_discr_eight_fin_one`.
- **Formalization**: Add the explicit hypothesis $n \ge 2$ (`hn : 2 ≤ n`), formalized as
  `Papers.arxiv_2012_13855.forall_mem_powerSum_eight_iff_isCoprime_discr`.

## Source & Attribution

- **Title**: *Trace and discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices*
- **Author(s)**: Rakesh Barai, Anuradha S. Garge
- **Copyright**: Copyright © 2020 Rakesh Barai, Anuradha S. Garge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13855 (`arXiv:2012.13855`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, background theorems, intermediate lemmas, trace criteria, discriminant
criteria, main theorem, and formalization notes counterexamples from `main.tex`
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms and no `sorry`.

Four unqualified statements in the source preprint (missing $n \ge 2$ in Theorems
, , and the Section 5 eighth-power discriminant theorem,
and an overstated converse in the first lemma of Section 3) are repaired with explicit compiling
counterexamples; see `## Formalization Notes`.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2012_13855` and are re-exported from
`Papers/arxiv_2012_13855.lean`:

- `Papers/arxiv_2012_13855/Defs.lean`: trace residue sets `sixthTraceModSet` ($S \subseteq R / 6R$)
  and `eighthTraceModSet` ($S_1 \subseteq R / 8R$); Section 1 background theorems (Vaserstein's
  sums-of-squares criterion, Richman's seven- and prime five-power theorems, Katre--Khule
  discriminant criterion, Katre--Garge generalized trace criteria, size monotonicity, and
  $k \in \{2, 3, 4, 5, 7\}$ trace/discriminant criteria with $n \ge 2$); Section 2 Mc Laughlin
  $2 \times 2$ matrix power and trace formulas.
- `Papers/arxiv_2012_13855/SixthPower.lean`: Section 3 explicit sixth-power trace formula, exact
  trace equivalence for the opening lemma, additive subgroup `sixthTraceModSubgroup`
  ($S \le R / 6R$), exact trace criterion for $M_2(R)$ (`mem_powerSumAddSubmonoid_six_fin_two_iff`),
  and sufficient trace criterion for $M_n(R)$ with $n \ge 2$
  (`mem_powerSumAddSubmonoid_six_of_mem_sixthTraceModSet`).
- `Papers/arxiv_2012_13855/EighthPower.lean`: Section 4 Witt ghost subring closure and matrix
  trace membership (`prop_powerps`, `prop_traceps`), additive subgroup `eighthTraceModSubgroup`
  ($S_1 \le R / 8R$), explicit decompositions of $4c^2$ and $8d$ as sums of traces of eighth
  powers, and the exact trace criterion for $M_n(R)$ with $n \ge 2$
  (`mem_powerSumAddSubmonoid_eight_iff`).
- `Papers/arxiv_2012_13855/DiscriminantCriteria.lean`: Section 5 power-residue equivalence for
  orders in algebraic number fields (`order_prime_pow_mod_tfae`), sixth- and eighth-power
  discriminant criteria over orders (`forall_mem_powerSum_six_iff_isCoprime_discr`,
  `forall_mem_powerSum_eight_iff_isCoprime_discr`), and the Introduction main theorem
  (`main_theorem_part_a`, `main_theorem_part_b`, `main_theorem`).
- `Papers/arxiv_2012_13855/ErrataWitnesses.lean`: explicit counterexamples under standard Lean
  axioms for the four items documented in `## Formalization Notes`.

## Reusable Library Modules

Paper-independent matrix power-sum and number-field order prerequisites are placed in `PaperLib`:

- `PaperLib.LinearAlgebra.Matrix.PowerSum.{Basic,KatreGarge,WittTrace,RichmanTrace,Richman,RichmanPrime}`
- `PaperLib.NumberTheory.NumberField.OrderPowerResidue`
