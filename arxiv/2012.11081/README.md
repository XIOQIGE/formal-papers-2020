# To Count Clean Triangles We Count on `imph(n)` (`arXiv:2012.11081`)

Lean 4 formalization of Mizan R. Khan and Riaz R. Khan, *"To count clean triangles we count on $imph(n)$"* (`arXiv:2012.11081`).

## Formalization Notes

Notes on mathematical discrepancies observed when formalizing Mizan R. Khan and Riaz R. Khan, *"To count clean triangles we count on $imph(n)$"* (`arXiv:2012.11081`, 2020), compiled from `main.tex` (lines 1–539).

### 1. Omitted $9 \nmid n$ condition in Main Theorem, Case (ii) (`main.tex:432`)

- **Source statement** (`main.tex:432-435`, Section 3.4, Main Theorem, Case (ii)):
  > If $n \equiv 0 \pmod{3}$ and all of the other prime divisors $p$ of $n$ satisfy the congruence $p \equiv 1 \pmod{6}$, then $\mathcal{T}(n) = \frac{imph(n) + 2^{\omega(n)} + 3}{6}$.
- **Note**: Earlier in Lemma  Case (ii) (`main.tex:389`), the hypothesis explicitly includes $n \not\equiv 0 \pmod{9}$ ($9 \nmid n$), because for multiples of $9$ the congruence $x^2 - x + 1 \equiv 0 \pmod{n}$ has $0$ solutions (Case (i)/(iii) of `main.tex:393, 428`), not $2^{\omega(n)-1}$. When restating the classification in the Main Theorem (`main.tex:432`), the condition $n \not\equiv 0 \pmod{9}$ was inadvertently omitted, causing Cases (i) and (ii) to overlap on integers such as $n = 9$ with contradictory formulas.
- **Counterexample** (`erratum_nine_not_dvd_counterexample` in `Papers/arxiv_2012_11081/MainTheorem.lean`):
  Take $n = 9$. Then $n$ is odd, $3 \mid 9$, and vacuously every prime divisor $p \ne 3$ of $9$ satisfies $p \equiv 1 \pmod{6}$. However, $\mathrm{imph}(9) = 3$, $\omega(9) = 1$, and there is $1$ clean lattice triangle of area $9/2$ up to unimodular equivalence ($\mathcal{T}(9) = 1$, matching Case (i) $(3 + 3)/6 = 1$), whereas Case (ii) without $9 \nmid n$ evaluates to
  \[
    \frac{\mathrm{imph}(9) + 2^{\omega(9)} + 3}{6} = \frac{3 + 2 + 3}{6} = \frac{4}{3} \ne 1.
  \]
- **Formalization**: `cleanTriangleCount_odd_case_ii`, `cleanTriangleCount_odd_case_ii_mul`, and `cleanTriangleCount_odd_case_ii_omega` include the explicit hypothesis `¬ 9 ∣ n`, matching `main.tex:389`.

### 2. Boundary case $n = 1$ under $1 \le x < n$ (`main.tex:369, 387, 400`)

- **Source statement** (`main.tex:369, 387, 391, 395, 400`, Section 3.3):
  After defining $IP(n) = \{x \in \mathbb{N} : 1 \le x \le n,\ \gcd(x-1,n) = \gcd(x,n) = 1\}$ with $1 \le x \le n$ (`main.tex:262`), the quadratic-congruence statements for arbitrary odd integers $n$ write the half-open range $1 \le x < n$ (`\#\{x : x^2 = 1 \pmod n, 1 \le x < n\} = 2^{\omega(n)}` at `main.tex:369`, `\#\{x : x^2 - x + 1 \equiv 0 \pmod n, 1 \le x < n\} = 2^{\omega(n)}` at `main.tex:387`, and the equality with $\{x : x^2 - x + 1 \equiv 0 \pmod n, x \in IP(n)\}$ at `main.tex:400`).
- **Note**: For odd $n \ge 3$, $x = n$ is never a root of $x^2 \equiv 1 \pmod{n}$ or $x^2 - x + 1 \equiv 0 \pmod{n}$, so $1 \le x < n$ and $1 \le x \le n$ agree. Under the paper's convention $\mathbb{N} = \{1, 2, \dots\}$ (`main.tex:26`), however, $n = 1$ is an odd natural number with $IP(1) = \{1\}$, $\mathrm{imph}(1) = 1$, $\omega(1) = 0$, $2^{\omega(1)} = 1$, and $\mathcal{T}(1) = 1$, whereas $\{x \in \mathbb{N} : 1 \le x < 1\} = \emptyset$ has cardinality $0 \ne 1$ and is not equal to $\{x : x^2 - x + 1 \equiv 0 \pmod{1},\ x \in IP(1)\} = \{1\}$.
- **Counterexample** (`erratum_one_Ico_counterexample` in `Papers/arxiv_2012_11081/MainTheorem.lean`):
  Evaluates both filters on `Finset.Ico 1 1` at $n = 1$, showing `0 ≠ 1` in both cardinalities and `∅ ≠ {1}` in the `ipFinset 1` filter comparison.
- **Formalization**: General odd-$n$ statements in `Papers/arxiv_2012_11081/QuadraticCongruences.lean` use `Finset.Icc 1 n` ($1 \le x \le n$) matching `ipFinset n`, and the literal `Finset.Ico 1 n` ($1 \le x < n$) statements are also proved under the hypothesis `3 ≤ n` (or prime-power hypotheses where `3 ≤ p ^ k`).

## Source & Attribution

- **Title**: *To count clean triangles we count on $imph(n)$*
- **Author(s)**: Mizan R. Khan, Riaz R. Khan
- **Copyright**: Copyright © 2020 Mizan R. Khan, Riaz R. Khan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11081 (`arXiv:2012.11081`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All compiled definitions, examples/figures, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `main.tex` (`arXiv:2012.11081`), including:
  - clean and empty lattice triangles, affine unimodular equivalence, Pick's theorem, and Burnside's lemma (Section 1);
  - horizontal-base unimodular normal form, Scott's inequality for lattice triangles (`B ≤ 2I + 7`), and both TikZ figure examples (`fig1_example`, `fig2_extreme_case`) (Section 2);
  - `imph(n)` multiplicativity and prime-power formulas, the anharmonic `S₃` group action on `IP(n)` and Burnside reduction for `𝒯(n)`, quadratic congruences modulo `n`, and the three-case counting theorem for `𝒯(n)` (Section 3);
  - Wintner's mean-value theorem, asymptotic mean value of `imph(n)/n`, Dirichlet series expansion, summatory asymptotics for `imph(n)` and `𝒯(n)`, Grosswald's `2^Ω(n)` / `2^ω(n)` bound, and the Feller–Tornier constant `C_{FT}` (`ζ(2)` product identity and asymptotic density interpretation) (Section 4).
- **Reader exercises left open in source**: The two open-ended exercises posed to the reader (`main.tex:246-247` for arbitrary convex lattice polygons and `main.tex:511` for clean lattice parallelograms) are left as exercises just as in the paper.
- **Formalization notes**: Two minor statement discrepancies (`9 ∤ n` omitted in `main.tex:432`, and `1 ≤ x < n` at `n = 1` in `main.tex:369, 387, 400`) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2012_11081`)

- `Papers/arxiv_2012_11081.lean`: root export re-exporting all eight modules below.
- `Papers/arxiv_2012_11081/Defs.lean`: `IsCleanLatticeTriangle`, `IsCleanTriangle`, `IsEmptyLatticeTriangle`, `IsEmptyTriangle`, `affineUnimodularMap`, `IsAffineUnimodularMap`, `UnimodularEquivPolygon`, `UnimodularEquivTriangle`, `pick_theorem`, `empty_iff_area_eq_half`, `clean_area_half_odd`, `burnside_lemma`, `ipFinset`, `imph`, `canonTriangle`, and `cleanTriangleCount`.
- `Papers/arxiv_2012_11081/ScottInequality.lean`: `unimod_map`, `fig1_example`, `scott_inequality`, `fig2_extreme_case`, and `fig2_extreme_case_equality`.
- `Papers/arxiv_2012_11081/ImphFunction.lean`: `ipEquivUnits`, `ipMulEquiv`, `imph_mul_of_coprime`, `imphFn_isMultiplicative`, `imph_prime_pow`, `imph_two_pow`, and factorization product formulas.
- `Papers/arxiv_2012_11081/QuadraticCongruences.lean`: root counts for `x^2 ≡ 1 [MOD n]` and `x^2 - x + 1 ≡ 0 [ZMOD n]`, `legendreSym_neg_three`, and `#Fix(g₂, n) = 1`.
- `Papers/arxiv_2012_11081/CleanTriangleBurnside.lean`: `cleanTriangleCount_even`, `exists_canonTriangle_of_clean`, extreme-point vertex bijection, `canonTriangle_unimodularEquiv_iff_mem_anharmonic`, `Equiv.Perm (Fin 3)` action on `ipFinset n`, orbit quotient equivalence, and `six_mul_cleanTriangleCount_eq`.
- `Papers/arxiv_2012_11081/MainTheorem.lean`: three-case formula for `cleanTriangleCount n`, explicit evaluations at `n = 1, 2, 3, 5, 7, 9, 21`, and compiling formalization notes counterexamples.
- `Papers/arxiv_2012_11081/ImphMeanValue.lean`: `wintner_mean_value_theorem`, `imphDiv_hasMeanValue`, `prod_odd_primes_eq_tsum_moebius`, `tendsto_sum_imph_div_sq`, and `grosswald_two_pow_bigOmega_bound` / `grosswald_two_pow_omega_bound`.
- `Papers/arxiv_2012_11081/MeanValue.lean`: `tendsto_sum_cleanTriangleCount_div_sq`, `fellerTornierConstant`, `fellerTornierConstant_eq_zeta_two_prod`, and `tendsto_density_evenPrimePowGtOne_eq_fellerTornier`.

### Shared Library Foundations (`PaperLib/`)

- `PaperLib/Geometry/Polygon/SimplePick.lean`: Pick's theorem for general (not necessarily convex) simple lattice polygons in `ℝ²` and `ℂ`.
- `PaperLib/NumberTheory/ArithmeticFunction/WintnerMeanValue.lean`: `ArithmeticFunction.HasMeanValue`, discrete partial summation, and Wintner's mean-value theorem.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2012_11081'
lake exe axioms --module 'Papers.arxiv_2012_11081'
```
