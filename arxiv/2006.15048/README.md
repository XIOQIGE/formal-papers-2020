# Arbitrary Positive Powers of Semicirculant and r-Circulant Matrices

Lean 4 formalization of `arXiv:2006.15048v1` (*Arbitrary positive powers of semicirculant and
r-circulant matrices* by Mohammed Moucouf).

## Formalization Notes

The notes below record two minor intermediate index/truncation discrepancies identified in the proof
of Lemma 2.2 while formalizing **Mohammed Mouçouf**, *"Arbitrary positive powers of semicirculant and
r-circulant matrices"* (`arXiv:2006.15048v1`, submitted 2020-06-26, updated 2020-08-04,
`main.tex`). Neither discrepancy affects the truth of Lemma 2.2,
Theorem 2.1, or any subsequent theorem in the manuscript.

---

### 1. Coordinate-Vanishing Threshold in $\Delta(m + 1, q, p)$

- **Source location (`arXiv:2006.15048v1`)**:
  - Section 2, Proof of Lemma 2.2 (`main.tex`, lines 308–310).
- **Note**:
  For $(k_1, \ldots, k_{m+1}) \in \Delta(m + 1, q, p)$ (1-indexed), subtracting
  $k_1 + \cdots + k_{m+1} = p$ from $k_1 + 2k_2 + \cdots + (m+1)k_{m+1} = q$ gives
  \[
    k_2 + 2k_3 + \cdots + (q - p) k_{q - p + 1} + \cdots + m k_{m+1} = q - p.
  \]
  Line 308 writes $(q - p + 1) k_{q - p + 1}$ as the coefficient of $k_{q - p + 1}$, and line 310
  infers "$k_j = 0$ for all $j \ge q - p + 1$". Because the actual coefficient of $k_{q - p + 1}$ is
  $q - p$ rather than $q - p + 1$, coordinate vanishing holds sharply for $j \ge q - p + 2$
  (0-indexed `q - p < j.val`), not at $j = q - p + 1$ (0-indexed `j.val = q - p`). Since $p \ge 1$,
  $q + 1 \ge q - p + 2$, so the subsequent inference "$k_j = 0$ for all $j \ge q + 1$" and the
  truncation equivalence Eq. (2.6) remain valid.
- **Lean counterexample**:
  `Papers.arxiv_2006_15048.exists_counterexample_deltaSet_sub_le` in
  `Papers/arxiv_2006_15048/RecursivePolynomial.lean` witnesses on $m = 2$, $q = 3$, $p = 2$ (with
  $1 \le p \le q \le m + 1$) that the tuple $(1, 1, 0) \in \Delta(3, 3, 2)$ has $k_2 = 1 \ne 0$
  (0-indexed `k ⟨1, _⟩ = 1`) even though $q - p = 1 \le 1$.
- **Formalized statement**:
  `Papers.arxiv_2006_15048.eq_zero_of_sub_lt_of_mem_deltaSet` proves the sharp bound
  `q - p < j.val → k j = 0` (1-indexed $j \ge q - p + 2$), and
  `Papers.arxiv_2006_15048.eq_zero_of_le_of_mem_deltaSet` proves the tail bound `q ≤ j.val → k j = 0`
  (1-indexed $j \ge q + 1$), yielding `Papers.arxiv_2006_15048.deltaSetEquivDeltaDiag` and
  `Papers.arxiv_2006_15048.deltaSetSuccEquiv`.

---

### 2. Degree Truncation Bound in the Polynomial Power Expansion $(a_1 X + \cdots + a_n X^n)^p$

- **Source location (`arXiv:2006.15048v1`)**:
  - Section 2, Proof of Lemma 2.2 (`main.tex`, lines 327–331 and
    342).
- **Note**:
  For an arbitrary sequence $\{a_n\}_{n \ge 1}$ in $R$ and $Q(X) = a_1 X + \cdots + a_n X^n$, lines
  327–331 apply the truncation equivalence Eq. (2.6) across the entire degree range
  $p \le i \le np$ to write
  \[
    Q(X)^p = \sum_{i=p}^{np} L(i, p) X^i.
  \]
  However, Eq. (2.6) identifies $\Delta(n, i, p)$ with $\Delta(i, p)$ only when $i \le n$ (or
  when $a_j = 0$ for all $j > n$): when $i > n$, tuples in $\Delta(i, p)$ can involve $a_{n+1},
  \ldots, a_i$, which do not appear in $Q(X)$. (In addition, line 342 prints the upper limit of the
  first factor as $m - i + 1$ rather than $m - p + 1$ as in line 346.) Selecting $n \ge m + 1$
  ensures $i \le n$ for every degree $i \le m + 1$ needed to extract the $X^{m+1}$-coefficient in
  the proof of Lemma 2.2.
- **Lean counterexample**:
  `Papers.arxiv_2006_15048.exists_counterexample_pow_sum_X_mul_untruncated` in
  `Papers/arxiv_2006_15048/RecursivePolynomial.lean` verifies over $R = \mathbb{Z}$ for the
  constant sequence $a_j = 1$, $n = 2$, and $p = 3$ that the $X^5$-coefficient of
  $(X + X^2)^3$ is $3$, whereas the $X^5$-coefficient of $\sum_{i=3}^6 L(i, 3) X^i$ is
  $L(5, 3) = 6 \ne 3$.
- **Formalized statement**:
  `Papers.arxiv_2006_15048.coeff_pow_sum_X_mul` establishes the exact coefficient identity
  `((∑ j ∈ Icc 1 n, C (a j) * X ^ j) ^ p).coeff i = bellPolyCoeff a i p` under the hypothesis
  `i ≤ n`, while `Papers.arxiv_2006_15048.pow_sum_X_mul_eq_sum_bellPolyCoeff` and
  `Papers.arxiv_2006_15048.pow_sum_X_mul_eq_sum_bellPolyCoeff_trunc` establish the full polynomial
  identity when `a j = 0` for all `j > n` (or with `a` truncated above `n`). Using
  `coeff_pow_sum_X_mul` with $n = m + 1$, `Papers.arxiv_2006_15048.bellPolyCoeff_succ_succ` proves
  Lemma 2.2 unconditionally for all $1 \le p \le m$.

## Source & Attribution

- **Title**: *Arbitrary positive powers of semicirculant and r-circulant matrices*
- **Author(s)**: Mohammed Moucouf
- **Copyright**: Copyright © 2020 Mohammed Moucouf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.15048 (`arXiv:2006.15048v1`); arXiv math.RA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, theorem, remark, and worked example in the compiled manuscript
(`main.tex`, Sections 1–4) is formalized **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) over an arbitrary commutative ring `R` with
identity, with zero `sorry`s, zero external axioms, and zero unproven conjecture hypotheses:

- **Recursive polynomial sequences & Bell-type multinomial coefficients (Section 2)**:
  Partition-tuple index sets $\Delta(m, q, p)$ (`deltaSet`) and $\Delta(m, p)$ (`deltaDiag`),
  sharp coordinate vanishing and support-truncation equivalences (`deltaSetEquivDeltaDiag`,
  `deltaSetSuccEquiv`), Bell-type multinomial double sequence $L(i, p)$ (`bellPolyCoeff`),
  univariate polynomial coefficient extraction (`coeff_pow_sum_X_mul`,
  `pow_sum_X_mul_eq_sum_bellPolyCoeff`), triangular recurrence (`bellPolyCoeff_succ_succ`, Lemma 2.2),
  variable-shift endomorphism $\nabla$ (`shiftOp`), and the explicit multinomial formula for
  recursive polynomial and $R$-module sequences (`recPoly_eq_sum`, `recModuleSeq_eq_sum`,
  Theorem 2.1).
- **Semicirculant, $r$-circulant & infinite semicirculant foundations (Sections 1, 3 & 4)**:
  Finite $r$-circulant matrices `rCirculant`, circulant matrices `circulantMat` (bridged to
  `(Matrix.circulant _)ᵀ`), first-row strip extraction `strip`, finite
  semicirculant matrices `semicirculant` decomposed in `TauCeti.superdiagonalShift`, column-finite
  infinite semicirculant matrices `infSemicirculant` in `ColFinite ℕ R`, the ring isomorphism
  `powerSeriesEquivInfSemicirculant` with `PowerSeries R`, the Hadamard floor-power operator
  `hadamardFloorPow` ($T_{n,r}$), and the basic $r$-circulant shift matrix `rCirculantShift`
  ($E_{n,r}$) with its power reduction modulo $n$ (Eq. (4.1)).
- **Powers of semicirculant matrices & recursive entry computation (Sections 1 & 3)**:
  Binomial power convention `powChoose` ($a^{k-p}\binom{k}{p} = \delta_{k,p}$ for $k \le p$, Eq. (3.2)),
  double sequences `semicirculantPowEntry` ($\pmb{a}_m^{(k)}$) and `semicirculantPowHat`
  ($\pmb{\widehat{a}}_m^{(k)}$), explicit power formulas for infinite and finite semicirculant
  matrices (`infSemicirculant_pow_eq`, `semicirculantSeq_pow_eq`, `semicirculant_pow_eq`,
  Theorem 3.1), auxiliary sequences `fSeq` and `gSeq`, formal indeterminate polynomial sequence
  `formalPowPoly`, recursive entry formula (`semicirculantPowEntry_succ`, Theorem 3.2, Eq. (3.6)),
  Remarks 3.3(1)–(5), Section 1 differential recurrence (`natCast_mul_semicirculantPowEntry_eq_sum`
  and unit-ring inverse form `semicirculantPowEntry_eq_unit_inv_mul_sum`), and Examples 3.4 and 3.5
  over $\mathbb{Z}/8\mathbb{Z}$.
- **Powers of $r$-circulant matrices (Sections 1 & 4)**:
  Zero-padded associated infinite sequence `rCirculantExtSeq`, Hadamard floor-power entries
  `rCirculantHadamardEntry`, multinomial weight slices `multinomialWeightSet` and Feng–Jiang
  modular-residue sets `fengJiangSet`, strip formulas (`strip_rCirculant_pow_eq_sum`,
  `strip_rCirculant_pow_eq_sum_hadamard`), finite-block and `finsum` series expansions for
  $C_{n,r}^k$ (`rCirculant_pow_eq_sum_range`, `rCirculant_pow_eq_finsum`,
  `rCirculant_pow_eq_finsum_of_hadamardFloorPow`, Theorem 4.1), representer polynomial evaluation
  via `circulantPoly` (`rCirculant_eq_aeval_circulantPoly`, Remark 4.2(1)), geometric strip
  weights (Remark 4.2(2)), Example 4.3 for $\mathrm{circ}_{5,-1}(5, 4, 3, 2, 1)^3$ over
  $\mathbb{Z}$, and closed-form two-strip formulas (`semicirculantPowEntry_twoStripVec`,
  `strip_rCirculant_twoStripVec_pow`, `strip_rCirculant_one_sub_one_pow`, Example 4.4,
  Eqs. (4.2)–(4.4)).

## Section-to-Module Mapping

| Paper Section (`arXiv:2006.15048v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.2)) & Section 2 (Eqs. (2.1)–(2.6), Theorem 2.1, Lemma 2.2) | `Papers.arxiv_2006_15048.RecursivePolynomial` | `deltaSet`, `deltaDiag`, `deltaSetSuccEquiv`, `bellPolyCoeff`, `coeff_pow_sum_X_mul`, `bellPolyCoeff_succ_succ`, `shiftOp`, `recModuleSeq`, `recPoly_eq_sum`, proof-step counterexamples |
| Sections 1, 3 & 4 (Eqs. (1.1), (1.3), (4.1), `T_{n,r}`, `E_{n,r}`, Remark 4.2(1)) | `Papers.arxiv_2006_15048.Semicirculant` | `IsColFinite`, `ColFinite`, `rCirculant`, `circulantMat`, `strip`, `semicirculant`, `semicirculant_eq_sum_superdiagonalShift_pow`, `infSemicirculant`, `powerSeriesEquivInfSemicirculant`, `hadamardFloorPow`, `rCirculantShift_pow_eq`, `rCirculant_pow_eq_rCirculant` |
| Section 1 (unnumbered differential recurrence) & Section 3 (Eqs. (3.1)–(3.6), Theorems 3.1–3.2, Remarks 3.3(1)–(5), Examples 3.4–3.5) | `Papers.arxiv_2006_15048.SemicirculantPowers` | `powChoose`, `semicirculantPowEntry`, `semicirculantPowHat`, `infSemicirculant_pow_eq`, `semicirculant_pow_eq`, `fSeq`, `gSeq`, `formalPowPoly`, `semicirculantPowEntry_succ`, Remarks 3.3(1)–(5), `natCast_mul_semicirculantPowEntry_eq_sum`, `example3_4_mat_pow`, `example3_5_mat_pow` |
| Section 1 (Eq. (1.2), unnumbered differential recurrence) & Section 4 (Theorem 4.1, Remarks 4.2, Examples 4.3–4.4, Eqs. (4.2)–(4.4)) | `Papers.arxiv_2006_15048.RCirculantPowers` | `semicirculantPowEntry_eq_unit_inv_mul_sum`, `rCirculantExtSeq`, `rCirculantHadamardEntry`, `multinomialWeightSet`, `fengJiangSet`, `circulantPoly`, `strip_rCirculant_pow_eq_sum`, `rCirculant_pow_eq_sum_range`, `rCirculant_pow_eq_finsum`, `rCirculant_eq_aeval_circulantPoly`, `example4_3_mat_pow_three`, `semicirculantPowEntry_twoStripVec`, `strip_rCirculant_one_sub_one_pow` |
