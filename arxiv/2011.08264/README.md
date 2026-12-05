# Spectra of Locally Matrix Algebras (`arXiv:2011.08264v1`)

Lean 4 formalization of Oksana Bezushchak, *Spectra of locally matrix algebras* (`arXiv:2011.08264v1`).

All proofs and formal refutations in this development are checked strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on canonical shared types from `Mathlib`, `TauCeti.NumberTheory.Supernatural`, and `PaperLib.RingTheory.SimpleRing`.

**Scope note on refuted statements**: All definitions, Theorem 1 (`Th1_Spec`), Examples 1–4, the full classification of saturated subsets of Steinitz numbers (Theorem 2, `Th_II.1.11_new`, including sharp repairs of Lemma 4, `Lem_II.1.5_new`, and Lemma 7, `Lem_II.1.8_new`), Lemmas 10–12 (`Lem_II.2.2_new`–`Lem_II.2.4_new`), the spectrum realization theorem (Theorem 3 (1), `Th_II.2.1_new`), the forward direction of Theorem 4 (`Th4_Spec`), the inclusion trichotomy (Lemma 16, `Lem_II.3.1_new`), and the forward direction of Theorem 5 (`Lem_II.3.2_new`) are formally proved under standard Lean axioms. Conversely, several literal statements in Sections 2, 4, and 5 fail when the algebra or Steinitz number carries an infinite prime exponent (for example `2^∞`); each refuted claim is formally disproved under standard Lean axioms in `Papers.arxiv_2011_08264`, its unproved positive converse/consequence is omitted, and details are recorded below in [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Spectra of locally matrix algebras*
- **Author(s)**: Oksana Bezushchak
- **Copyright**: Copyright © 2020 Oksana Bezushchak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08264v1 (`arXiv:2011.08264v1`); arXiv math.RA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Each refuted literal statement below is disproved in `namespace Papers.arxiv_2011_08264` strictly under standard Lean axioms (with all standing and local hypotheses intact), paired with public standing-hypothesis non-vacuity witnesses (`Papers.arxiv_2011_08264.standing_nonvacuity_dyadic_spec`, `Papers.arxiv_2011_08264.standing_nonvacuity_finSuppMatrix_spec`, and `Papers.arxiv_2011_08264.standing_nonvacuity_lem_II_3_2_new`), and further explained in [Formalization Notes](#formalization-notes):

- **Lemma 13 (`Lem_II.2.5_new`)** (`main.tex:407`, `arXiv:2011.08264v1`): refuted by `Papers.arxiv_2011_08264.not_lem_II_2_5_new` (witnessed over any field `F` by `Algebra.dyadicLocallyMatrixAlgebra F` with `e₁ = 1` and a rank-`1` idempotent `e₂ ≠ 1`, see [Formalization Notes](#formalization-notes)).
  - Downstream results not formalized (depend on refuted Lemma 13): the positive corner-isomorphism extension statement of Lemma 14 (`Lem_II.2.6_new`, `main.tex:416`) is omitted and directly refuted below.
- **Lemma 14 (`Lem_II.2.6_new`)** (`main.tex:416`, `arXiv:2011.08264v1`): refuted by `Papers.arxiv_2011_08264.not_lem_II_2_6_new` (witnessed by `A = B = Algebra.dyadicLocallyMatrixAlgebra F` with `e = 1` and `f = e₂ ≠ 1`, see [Formalization Notes](#formalization-notes)).
  - Downstream results not formalized (depend on refuted Lemma 14): the positive spectrum-uniqueness claim of Theorem 3 (2) (`Th_II.2.1_new`, `main.tex:159`, proof `main.tex:429–438`) is omitted and directly refuted below.
- **Lemma 15 (`Lem_II.2.7_new`)** (`main.tex:421`, `arXiv:2011.08264v1`): refuted by `Papers.arxiv_2011_08264.not_lem_II_2_7_new` (witnessed by `Algebra.dyadicLocallyMatrixAlgebra F` with `e₁ = 1`, `s₁ = 2^∞`, and `s₂ = 3 · 2^∞`, see [Formalization Notes](#formalization-notes)).
  - Downstream results not formalized (depend on refuted Lemma 15): the positive isomorphism claim of Theorem 3 (2) (`Th_II.2.1_new`, `main.tex:159`) and the converse approximative-corner embedding claim of Theorem 5 (`Lem_II.3.2_new` `←`, `main.tex:469`, proof `main.tex:472–478`) are omitted and both are directly refuted below.
- **Theorem 3 (2) (`Th_II.2.1_new`)** (`main.tex:159`, `arXiv:2011.08264v1`): refuted by `Papers.arxiv_2011_08264.not_th_II_2_1_new_two` (witnessed by unital `Algebra.dyadicLocallyMatrixAlgebra F` and non-unital `Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)`, both countable-dimensional locally matrix with spectrum `S(∞, 2^∞)` as shown in `Papers.arxiv_2011_08264.spec_dyadicLocallyMatrixAlgebra` and `Papers.arxiv_2011_08264.spec_finSuppMatrix_dyadic`, see [Formalization Notes](#formalization-notes)).
  - Downstream results not formalized (depend on refuted Theorem 3 (2)): the converse embedding claim of Theorem 5 (`Lem_II.3.2_new`, `main.tex:469–478`) is omitted and directly refuted below.
- **Theorem 4 (`Th4_Spec`, `←`)** (`main.tex:169`, `arXiv:2011.08264v1`): the necessity implication is proved in `Papers.arxiv_2011_08264.th4_Spec_forward`, while the biconditional / converse sufficiency claim is refuted by `Papers.arxiv_2011_08264.not_th4_Spec` (witnessed by non-unital `Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)`, whose spectrum equals `S(1/1, 2^∞)`, see [Formalization Notes](#formalization-notes)).
  - Downstream results not formalized (depend on refuted Theorem 4): none (no later theorem depends on the converse of Theorem 4).
- **Theorem 5 (`Lem_II.3.2_new`, `←`)** (`main.tex:469`, `arXiv:2011.08264v1`): the forward implication is proved in `Papers.arxiv_2011_08264.lem_II_3_2_new_forward`, while the biconditional / converse embedding claim is refuted by `Papers.arxiv_2011_08264.not_lem_II_3_2_new` via `Papers.arxiv_2011_08264.not_exists_injective_finSuppMatrix_dyadic` and `Papers.arxiv_2011_08264.standing_nonvacuity_lem_II_3_2_new` (see [Formalization Notes](#formalization-notes)).
  - Downstream results not formalized (depend on refuted Theorem 5): none (Section 5 concludes with Theorem 5).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2011_08264.lean](Papers/arxiv_2011_08264/) | Barrel export importing all seven submodules |
| [Papers/arxiv_2011_08264/Defs.lean](Papers/arxiv_2011_08264/Defs.lean) | `omegaSet`, `divNat`, `ratMul`, `FinDivides`, `RationallyConnected`, `IsSaturated`, canonical sets, `multBound`, `multBoundNat`, `spec`, `idemLe`, `idemLt`, `IsApproximativeCorner` |
| [Papers/arxiv_2011_08264/SpectrumSaturated.lean](Papers/arxiv_2011_08264/SpectrumSaturated.lean) | `th1_Spec` (Theorem 1), Examples 1–4, Lemma 6 (`Lem_II.1.7_new`), standing non-vacuity witnesses |
| [Papers/arxiv_2011_08264/SaturatedDensity.lean](Papers/arxiv_2011_08264/SaturatedDensity.lean) | `lem_II_1_2_new`, `lem_II_1_3_new_part1`/`2`, `lem_II_1_4_new`, repaired `lem_II_1_5_new` & literal counterexample `not_lem_II_1_5_new_literal`, `lem_II_1_6_new` |
| [Papers/arxiv_2011_08264/SaturatedClassification.lean](Papers/arxiv_2011_08264/SaturatedClassification.lean) | `not_lem_II_1_8_new`, repaired `lem_II_1_8_new_of_finiteExponents`, `lem_II_1_9_new`, `lem_II_1_10_new`, `th_II_1_11_new` |
| [Papers/arxiv_2011_08264/CornerExtensions.lean](Papers/arxiv_2011_08264/CornerExtensions.lean) | `lem_II_2_2_new`, `lem_II_2_3_new`, `lem_II_2_4_new`, dyadic spectra, `not_lem_II_2_5_new`, `not_lem_II_2_6_new`, `not_lem_II_2_7_new` |
| [Papers/arxiv_2011_08264/Realization.lean](Papers/arxiv_2011_08264/Realization.lean) | `spec_matrix`, `spec_finSuppMatrix`, `th_II_2_1_new_one`, `th4_Spec_forward`, `not_th_II_2_1_new_two`, `not_th4_Spec` |
| [Papers/arxiv_2011_08264/Embeddings.lean](Papers/arxiv_2011_08264/Embeddings.lean) | `lem_II_3_1_new`, `isNonUnitalLocallyMatrix_of_isApproximativeCorner`, `lem_II_3_2_new_forward`, `not_exists_injective_finSuppMatrix_dyadic`, `not_lem_II_3_2_new` |

## Summary of Main Paper Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2011_08264.*`) | Outcome |
| :--- | :--- | :--- |
| Theorem 1 (`Th1_Spec`, L123, L176–188) | `th1_Spec` | Proved unconditionally (handles finite and infinite prime exponents in `st(e₃ A e₃)`) |
| Examples 1–4 (L129–143) & Lemma 6 (`Lem_II.1.7_new`, L284) | `isSaturated_natIntervalSet`, `isSaturated_natSet`, `isSaturated_satInftySet`, `satInftySet_eq_of_mem`, `satInftySet_of_isNatural`, `isSaturated_satClosedSet`, `isSaturated_satOpenSet_of_pos` | Proved unconditionally |
| Lemma 1 (`Lem_II.1.2_new`, L200) | `lem_II_1_2_new`, `lem_II_1_2_new_finiteExponents` | Proved unconditionally |
| Lemma 2 (`Lem_II.1.3_new`, L214) | `lem_II_1_3_new_part1`, `lem_II_1_3_new_part2` | Proved unconditionally |
| Equations (1)–(4) & Lemma 3 (`Lem_II.1.4_new`, L226–240) | `multBoundNat_dvd_le`, `multBoundNat_div_eq`, `multBoundNat_ratio_bounds`, `lem_II_1_4_new` | Proved unconditionally |
| Lemma 4 (`Lem_II.1.5_new`, L255–262) | `lem_II_1_5_new`, `not_lem_II_1_5_new_literal` | Literal `(a / b)` typo disproved; sharp `(b / a)` version proved |
| Lemma 5 (`Lem_II.1.6_new`, L275) | `lem_II_1_6_new` | Proved unconditionally |
| Lemma 7 (`Lem_II.1.8_new`, L292) | `lem_II_1_8_new_of_finiteExponents`, `not_lem_II_1_8_new` | Literal claim disproved at `s = 2^∞`; sharp finite-exponents version proved |
| Lemma 8 (`Lem_II.1.9_new`), Lemma 9 (`Lem_II.1.10_new`), Theorem 2 (`Th_II.1.11_new`, L303, L315, L145) | `lem_II_1_9_new_sharp`, `lem_II_1_9_new`, `lem_II_1_10_new`, `th_II_1_11_new` | Proved unconditionally |
| Lemma 10 (`Lem_II.2.2_new`, L337) & Equation (5) (`Spec_M_inf`, L343–346) | `lem_II_2_2_new`, `lem_II_2_2_new_of_isApproximativeCorner`, `spec_matrix`, `spec_finSuppMatrix`, `spec_dyadicLocallyMatrixAlgebra`, `spec_finSuppMatrix_dyadic` | Proved unconditionally |
| Lemma 11 (`Lem_II.2.3_new`), Lemma 12 (`Lem_II.2.4_new`, L386, L396) | `lem_II_2_3_new`, `lem_II_2_4_new` | Proved unconditionally (`lem_II_2_3_new` holds for any associative `F`-algebra) |
| Lemmas 13–15 (`Lem_II.2.5_new`–`Lem_II.2.7_new`, L407–422) | `not_lem_II_2_5_new`, `not_lem_II_2_6_new`, `not_lem_II_2_7_new` | Formally refuted (dyadic CAR algebra) |
| Theorem 3 (`Th_II.2.1_new`, L157–161) | `th_II_2_1_new_one`, `not_th_II_2_1_new_two` | Part `(1)` proved; Part `(2)` formally refuted |
| Theorem 4 (`Th4_Spec`, L169–170) | `th4_Spec_forward`, `not_th4_Spec` | Necessity (`→`) proved; converse (`←`) formally refuted |
| Lemma 16 (`Lem_II.3.1_new`, L451) & approximative-corner closure (L465) | `lem_II_3_1_new`, `isNonUnitalLocallyMatrix_of_isApproximativeCorner` | Proved unconditionally |
| Theorem 5 (`Lem_II.3.2_new`, L469–471) | `lem_II_3_2_new_forward`, `not_lem_II_3_2_new` | Forward (`→`) proved; converse (`←`) formally refuted |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2011_08264
lake exe axioms --module Papers.arxiv_2011_08264
```

## Formalization Notes

This note documents the mathematical discrepancies observed when formalizing Oksana Bezushchak, *Spectra of locally matrix algebras* (`main.tex`, `arXiv:2011.08264v1`). Every counterexample and refutation below is formally proved in Lean 4 inside `namespace Papers.arxiv_2011_08264` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Repaired Statement Discrepancies

### 1.1 Lemma 4 (`Lem_II.1.5_new`, `main.tex:255`, `arXiv:2011.08264v1`): inverted scaling factor

- **Source statement**: For infinite Steinitz numbers `s, s' ∈ S` with `s' = (a / b) · s` (`a, b ∈ ℕ`, `b ∈ Ω(s)`), `main.tex:255` states `r(s') = (a / b) · r(s)`.
- **Discrepancy**: The paper's own proof (`main.tex:258–262`, showing `m · r(m s) = r(s)`) and its application in the proof of Lemma 7 (`Lem_II.1.8_new`, `main.tex:294`, passing from `S(r, s₁)` to `S(r · b / a, s₂)`) establish and use the reciprocal identity `r(s') = (b / a) · r(s)`.
- **Counterexample**: `Papers.arxiv_2011_08264.not_lem_II_1_5_new_literal` (`Papers/arxiv_2011_08264/SaturatedDensity.lean`), constructed from `s = ∏_p p`, `S = satClosedSet 2 s`, `a = 2`, `b = 1`, `s' = 2 s ∈ S`, where `r(s) = 2` and `r(2 s) = 1 ≠ (2 / 1) · 2 = 4`.
- **Sharp repair**: `Papers.arxiv_2011_08264.lem_II_1_5_new` proves `satDensity S s' = (b / a) * satDensity S s`.

### 1.2 Lemma 7 (`Lem_II.1.8_new`, `main.tex:292`, `arXiv:2011.08264v1`): missing finite-prime-exponents hypothesis

- **Source statement**: For coprime `u, v ∈ ℕ`, `r = u / v`, an infinite Steinitz number `s` with `v ∈ Ω(s)`, any `r' ∈ [1, ∞)`, and any `s' ∈ SN`, `main.tex:292` asserts `S⁺(r, s) ≠ S(r', s')`.
- **Discrepancy**: When `s` has an infinite prime exponent (`s p = ⊤`), multiplication by `p` leaves `s` invariant (`(p · a / (p · b)) · s = (a / b) · s`), collapsing the strict boundary of `S⁺(r, s)`. In particular, for `s = 2^∞` and `r = 1 / 1`, `S⁺(1, 2^∞) = S(1, 2^∞) = S(∞, 2^∞)`.
- **Counterexample**: `Papers.arxiv_2011_08264.not_lem_II_1_8_new` (via `Papers.arxiv_2011_08264.satOpenSet_one_dyadic_eq_satClosedSet`, `Papers/arxiv_2011_08264/SaturatedClassification.lean`), using `u = v = 1`, `r' = 1`, and `s = s' = dyadicSupernatural`.
- **Sharp repair**: `Papers.arxiv_2011_08264.lem_II_1_8_new_of_finiteExponents` proves `satOpenSet (u / v) s ≠ satClosedSet r' s'` under the additional hypothesis `∀ p, s p ≠ ⊤` (which suffices for all saturated sets of finite type by `lem_II_1_2_new_finiteExponents`, leaving Theorem 2, `Th_II.1.11_new`, intact).

### 2. Refuted Key Results

The following literal statements in Sections 2, 4, and 5 fail in general when `st(A)` or `Spec(A)` involves a Steinitz number with an infinite prime exponent (such as `2^∞`). All six claims are formally disproved over every field `F` under standard Lean axioms, and unproved positive consequences depending on them are omitted.

### 2.1 Lemma 13 (`Lem_II.2.5_new`, `main.tex:407–409`, `arXiv:2011.08264v1`)

- **Source statement**: Any isomorphism `φ : e₁ A e₁ → e₂ A e₂` between corners of nonzero idempotents `e₁, e₂` in a unital locally matrix algebra `A` extends to an automorphism of `A`.
- **Discrepancy**: In `main.tex:410`, equality of corner Steinitz numbers `(r₁ / n) · st(A) = (r₂ / n) · st(A)` does not imply `r₁ = r₂` when `st(A)` has an infinite prime exponent: factors dividing primes with infinite exponent are absorbed into `st(A)`.
- **Formal refutation**: `Papers.arxiv_2011_08264.not_lem_II_2_5_new` (`Papers/arxiv_2011_08264/CornerExtensions.lean`), witnessed by `A = Algebra.dyadicLocallyMatrixAlgebra F`, `e₁ = 1`, and a rank-`1` idempotent `e₂ ∈ M₂(F) ⊆ A` (`e₂ ≠ 1`): both corners are isomorphic to `A`, whereas any unital automorphism `Φ` of `A` maps `1` to `1 ≠ e₂`.

### 2.2 Lemma 14 (`Lem_II.2.6_new`, `main.tex:416–418`, `arXiv:2011.08264v1`)

- **Source statement**: Any isomorphism `e A e → f B f` between corners of isomorphic unital locally matrix algebras `A` and `B` extends to an isomorphism `A → B`.
- **Formal refutation**: `Papers.arxiv_2011_08264.not_lem_II_2_6_new` (`Papers/arxiv_2011_08264/CornerExtensions.lean`), witnessed by `A = B = Algebra.dyadicLocallyMatrixAlgebra F`, `e = 1`, and a rank-`1` idempotent `f ≠ 1`.

### 2.3 Lemma 15 (`Lem_II.2.7_new`, `main.tex:421–427`, `arXiv:2011.08264v1`)

- **Source statement**: If `A` is unital locally matrix, `s₁, s₂ ∈ Spec(A)` satisfy `s₂ / s₁ > 1`, and `e₁ ∈ A` is an idempotent with `st(e₁ A e₁) = s₁`, then there exists an idempotent `e₂ > e₁` with `st(e₂ A e₂) = s₂`.
- **Discrepancy**: The proof (`main.tex:425`) infers `r₂ > r₁` from `s₂ / s₁ > 1` via `sᵢ = (rᵢ / n) · st(A)`. For `A = Algebra.dyadicLocallyMatrixAlgebra F` (`st(A) = 2^∞`), the ratio `(3 / 4) · 2^∞ = 3 · 2^∞` lies in `Spec(A)` with `s₂ = 3 · s₁ > s₁`, yet `r₂ = 3 < 4 = r₁` at `e₁ = 1`, and no idempotent `e₂ ∈ A` satisfies `e₂ > 1`.
- **Formal refutation**: `Papers.arxiv_2011_08264.not_lem_II_2_7_new` (`Papers/arxiv_2011_08264/CornerExtensions.lean`).

### 2.4 Theorem 3 (2) (`Th_II.2.1_new`, `main.tex:159`, proof `main.tex:429–438`, `arXiv:2011.08264v1`)

- **Source statement**: If `A` and `B` are countable-dimensional locally matrix algebras with `Spec(A) = Spec(B)`, then `A ≅ B`.
- **Discrepancy**: Over any field `F`, the unital dyadic CAR algebra `A = Algebra.dyadicLocallyMatrixAlgebra F` and its non-unital stabilization `B = Matrix.FinSuppMatrix ℕ A` are both countable-dimensional locally matrix algebras with identical spectrum `S(∞, 2^∞) = S(1, 2^∞)` (`spec_dyadicLocallyMatrixAlgebra` and `spec_finSuppMatrix_dyadic`), yet `A` has an identity element and `B` does not, so `A ≇ B`. In addition, the paper's back-and-forth proof (`main.tex:429–438`) invokes the refuted Lemma 14 (`Lem_II.2.6_new`) and Lemma 15 (`Lem_II.2.7_new`).
- **Formal refutation**: `Papers.arxiv_2011_08264.not_th_II_2_1_new_two` (`Papers/arxiv_2011_08264/Realization.lean`).

### 2.5 Theorem 4 (`Th4_Spec`, `←`, `main.tex:169–170`, proof `main.tex:442`, `arXiv:2011.08264v1`)

- **Source statement**: A locally matrix algebra `A` is unital if and only if `Spec(A) = {1, ..., n}` or `Spec(A) = S(r, s)` (`s ∈ SN \ ℕ`, `r = u / v`, `v ∈ Ω(s)`).
- **Discrepancy**: The forward implication (`→`, proved in `Papers.arxiv_2011_08264.th4_Spec_forward`) holds, while the converse (`←`) fails when `s` has an infinite prime exponent: `S(1/1, 2^∞) = S(∞, 2^∞)` contains no maximum element in the finite-divisibility/scaling sense and is realized by the non-unital algebra `Matrix.FinSuppMatrix ℕ (Algebra.dyadicLocallyMatrixAlgebra F)`.
- **Formal refutation**: `Papers.arxiv_2011_08264.not_th4_Spec` (`Papers/arxiv_2011_08264/Realization.lean`).

### 2.6 Theorem 5 (`Lem_II.3.2_new`, `←`, `main.tex:469–478`, `arXiv:2011.08264v1`)

- **Source statement**: For countable-dimensional locally matrix algebras `A` and `B`, `B` embeds in `A` as an approximative corner if and only if `Spec(B) ⊆ Spec(A)`.
- **Discrepancy**: The forward implication (`→`, proved in `Papers.arxiv_2011_08264.lem_II_3_2_new_forward`) holds, while the converse (`←`) fails for `A = Algebra.dyadicLocallyMatrixAlgebra F` and `B = Matrix.FinSuppMatrix ℕ A`. Here `Spec(B) = Spec(A) = S(∞, 2^∞)`, yet `A` admits a normalized rank taking values in `[0, 1]` whereas `B` contains infinitely many pairwise orthogonal mutually equivalent nonzero idempotents (`Matrix.FinSuppMatrix.single k k 1`), ruling out any injective non-unital algebra homomorphism `B → A`. In addition, the paper's proof (`main.tex:472–478`) relies on Lemma 15 (`Lem_II.2.7_new`) and Theorem 3 (2) (`Th_II.2.1_new`).
- **Formal refutation**: `Papers.arxiv_2011_08264.not_lem_II_3_2_new` (`Papers/arxiv_2011_08264/Embeddings.lean`), paired with `Papers.arxiv_2011_08264.not_exists_injective_finSuppMatrix_dyadic` and the joint hypothesis witness `Papers.arxiv_2011_08264.standing_nonvacuity_lem_II_3_2_new`.
