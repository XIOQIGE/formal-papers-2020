# Formalization of `arXiv:2009.12854v1`

Lean 4 formalization of Goutam Haldar, *Uniqueness of a meromorphic function and its linear difference polynomial sharing two sets with finite weight* (`main.tex`, `arXiv:2009.12854v1`). All formalized definitions, lemmas, examples, counterexamples, and amended statements compile **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Uniqueness of a meromorphic function and its linear difference polynomial sharing two sets with finite weight*
- **Author(s)**: Goutam Haldar
- **Copyright**: Copyright © 2020 Goutam Haldar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.12854 (`arXiv:2009.12854`, version formalized: `arXiv:2009.12854v1`); arXiv math.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Disposition

All sound definitions, background lemmas (`Lemmas 2.1, 2.2, 2.3, 2.4`), remarks (`Remark 1.1`), and examples (`Examples 1.2–1.5`, including the infinite-order example) are proved faithfully under standard Lean axioms.

For every claim whose literal statement in `main.tex` requires repair (equation (1.4), equation (1.6), `Example 1.1`, `Example 1.6`, `Lemma 2.5`, `Lemma 2.6`, `Lemma 2.7`, `Lemma 2.8`, `Theorem 1.1`, and `Corollary 1.1`), this formalization provides explicit counterexample/discrepancy witnesses alongside verified repaired theorems under standard Lean axioms. In particular, `Lemma 2.5` is formally disproved even under the corrected parameter condition `IsPolyParamsCorrected` (with all roots of `P(z)` simple and corrected `\beta_j = a / \gamma_j^*`) and repaired by restoring the `2m` denominator-root pole terms; `Theorem 1.1` and `Corollary 1.1` are proved under `IsPolyParamsCorrected` for `n \ge 2m + 6` (meromorphic transcendental functions) and `n \ge 2m + 5` (entire transcendental functions), without needing finite order, while an explicit infinite-order counterexample at `n = 2m + 3` (`n = 5, m = 1`) under `IsPolyParamsCorrected` shows that the compiled proof's order-free method cannot reach `n = 2m + 3`. See [Formalization Notes](#formalization-notes) for exact details.

## Formalization Notes

Formalization notes, counterexample witnesses, and repaired statements for Goutam Haldar, *Uniqueness of a meromorphic function and its linear difference polynomial sharing two sets with finite weight* (`main.tex`, `arXiv:2009.12854v1`). All disproofs, discrepancy witnesses, and amended results below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Main Counting Estimate and Headline Results

### 1.1 `Lemma 2.5` (`main.tex:204-213`, `arXiv:2009.12854v1`)

- **Compiled claim**: Under the polynomial setup with `n \ge 2m + 3`, `H \not\equiv 0`, `F, G` sharing `(1, t)` (`2 \le t < \infty`), and `f, L(z, f)` sharing `(\infty, k)`, the inequality
  `n(m + \frac{1}{2})\{T(r, f) + T(r, L)\} \le 2\{\overline{N}(r, 0; f) + \overline{N}(r, 0; L)\} + \overline{N}(r, \infty; f) + \overline{N}(r, \infty; L) + \sum_{j=1}^m N_2(r, \beta_j; F) + \sum_{j=1}^m N_2(r, \beta_j; G) + \overline{N}_*(r, \infty; f, L) - (t - \frac{3}{2}) \overline{N}_*(r, 1; F, G) + S(r, f) + S(r, L)`
  is stated to hold.
- **Note**: In the proof (`main.tex:208-212`), `\overline{N}(r, \infty; F)` and `\overline{N}(r, \infty; G)` are replaced by `\overline{N}(r, \infty; f)` and `\overline{N}(r, \infty; L)` without accounting for the poles of `F = W(f)` and `G = W(L)` arising from the `2m` simple roots `\delta_1, \dots, \delta_{2m}` of `bz^{2m} + cz^m + d = 0` (which contribute `\sum_{i=1}^{2m} (N_2(r, \delta_i; f) + N_2(r, \delta_i; L))`, up to `2m(T(r, f) + T(r, L))`). This failure persists even after restoring `\omega_j^{-n}` in `\gamma_j^*` (`IsPolyParamsCorrected`), ensuring all `n` roots of `P(z)` are simple, and using the corrected values `\beta_j = a / \gamma_j^*`.
- **Formal disproof under `IsPolyParamsCorrected`** (`Lemma28Witness.lean`, `Lemma28Disproof.lean`):
  - `Papers.arxiv_2009_12854.lemma_2_8_disproof` and `Papers.arxiv_2009_12854.lemma_2_8_literal_false`: instantiate `n = 5, m = 1`, `b = 10/3, c = 5, d = 2`, `a = -\frac{11}{18} - \frac{5\sqrt{105}}{54}`, satisfying **both** `IsPolyParamsCorrected` and `IsPolyParams` with all `5` roots of `P(z)` simple and `\beta_1 = a / \gamma_1^* \ne 0`. Setting `s = \frac{3 + \sqrt{105}}{8}` (a root of `P`), `A = \frac{75 + 9\sqrt{105}}{32} > 0`, and `K = A^3`, the algebraic involution identity `P(s + A/w) = (K / w^6) P(s + w)` (`lem28_polyP_involution_eq`) implies that the entire transcendental functions `f(z) = s + \sqrt{A}\, e^{e^z}` (`lem28Fn`) and `L(z, f) = f(z + \pi i) = s + \sqrt{A}\, e^{-e^z}` (`lem28Shift`) share `(S, \infty)` and `(\infty, \infty)` with `H(F, G) \not\equiv 0`, yet the left-hand side grows as `\frac{15}{2}(T(r, f) + T(r, L))` while the right-hand side is bounded by `7(T(r, f) + T(r, L)) + S(r, f) + S(r, L)`.
- **Repaired `Lemma 2.5`** (`Lemma28Local.lean`, `Lemma28Repaired.lean`):
  - `Papers.arxiv_2009_12854.lemma_2_8_repaired`: under `IsPolyParamsCorrected`, restores the `2m` denominator-root terms `\sum_{i=1}^{2m} N_2(r, \delta_i; f) + \sum_{i=1}^{2m} N_2(r, \delta_i; L)` on the right-hand side and proves the resulting Nevanlinna inequality for all `2 \le t < \infty` and `k : \mathbb{N}`.

### 1.2 `Theorem 1.1` (`main.tex:135-138`) and `Corollary 1.1` (`main.tex:140-142`, `arXiv:2009.12854v1`)

- **Compiled claim**: Under `IsPolyParams` (intended `IsPolyParamsCorrected` with all roots of `P(z)` simple), `n \ge 2m + 3`, `m \ge 1`, and a transcendental meromorphic function `f` of finite order sharing `(S, 3)` and `(\{\infty\}, 0)` with an admissible linear difference polynomial `L(z, f)` (resp. `\Delta_p^k f` in `Corollary 1.1`, where `main.tex:141` also has typographical cross-references citing `Corollary 1.1` and `L(z,f)` in place of `Theorem 1.1` and `\Delta_p^k f`), one has `f \equiv L(z, f)` (resp. `f \equiv \Delta_p^k f`).
- **Note**:
  1. In the compiled proof of `Theorem 1.1` (`main.tex:294-367`), four ingredients need correction: (i) restoring `\omega_j^{-n}` in `\gamma_j^*` (`IsPolyParamsCorrected`, §2.1); (ii) restoring the `2m` denominator-root pole terms in `Lemma 2.5` (§1.1); (iii) replacing the invalid simultaneous `m`-root factorization in equation (1.6) with the single-root triple-factor bound `N_2(r, \beta_j; F) \le (n - 1) T(r, f) + O(1)` (§2.2); and (iv) replacing `(nk + n - 1)` in `Lemma 2.6` with `(n - 2m)(k + 1) - 1` (§2.5) and adding `\gcd(n, m) = 1` in `Lemma 2.7` (§2.6).
  2. Carrying out Case 1 (`H \not\equiv 0`, `Theorem11Case1.lean`) with these corrected estimates yields `((n - 2m)/2 - 2 - 3/(n - 2m - 1))(T(r, f) + T(r, L)) \le S(r, f) + S(r, L)` for meromorphic functions (requiring `n \ge 2m + 6`) and `((n - 2m)/2 - 2)(T(r, f) + T(r, L)) \le S(r, f) + S(r, L)` for entire functions (requiring `n \ge 2m + 5`). Case 2 (`H \equiv 0`, `Theorem11Case2.lean`) proves `f \equiv L` for all `n \ge 2m + 5` (noting also that at `main.tex:346`, `2n - 2m - 4` simple roots of `\Phi` yield `(n - m - 4) T(r, h) \le S(r, h)` rather than `(n - m - 3) T(r, h) \le S(r, h)`).
  3. Notably, the compiled proof never invokes finite order (`IsFiniteNevanlinnaOrder f`). Without finite order, `Theorem 1.1` is strictly false at `n = 2m + 3` (`n = 5, m = 1`) even under `IsPolyParamsCorrected` and simple roots of `P(z)`, as witnessed by `lem28Fn` and `lem28Shift`. For finite-order functions in the narrow degree gap `n \in \{2m + 3, 2m + 4, 2m + 5\}` (meromorphic) or `n \in \{2m + 3, 2m + 4\}` (entire), the compiled proof does not apply because it relies on the false `Lemma 2.5` and never uses finite-order shift estimates.
- **Formalized repaired theorems, witnesses, and infinite-order boundary disproofs** (`Theorem11*.lean`, `Refutation.lean`):
  - `Papers.arxiv_2009_12854.theorem_1_1_repaired` (`Theorem11.lean`): proves `f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f` for arbitrary-order transcendental meromorphic `f` under `IsPolyParamsCorrected` and `2m + 6 \le n`.
  - `Papers.arxiv_2009_12854.theorem_1_1_repaired_entire` (`Theorem11.lean`): proves `f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f` for transcendental entire `f, L` under `IsPolyParamsCorrected` and `2m + 5 \le n`.
  - `Papers.arxiv_2009_12854.corollary_1_1_repaired` and `Papers.arxiv_2009_12854.corollary_1_1_repaired_entire` (`Theorem11.lean`): derive the corresponding `f =ᶠ[codiscrete ℂ] (Δ_[p])^[k] f` uniqueness results via `remark_1_1`.
  - `Papers.arxiv_2009_12854.theorem_1_1_repaired_nonvacuous`, `Papers.arxiv_2009_12854.corollary_1_1_repaired_nonvacuous` (`Theorem11.lean`), and `Papers.arxiv_2009_12854.theorem_1_1_standing_hypotheses_nonvacuous` (`Refutation.lean`): unconditional non-degenerate joint-hypothesis witnesses.
  - `Papers.arxiv_2009_12854.theorem_1_1_without_finite_order_disproof` (`k = 0`) and `Papers.arxiv_2009_12854.theorem_1_1_without_finite_order_disproof_higher_order` (`k = 1`, distinct shifts, coefficients summing to `1`) (`Refutation.lean`): show that without `IsFiniteNevanlinnaOrder`, uniqueness fails at `n = 2m + 3` (`n = 5, m = 1`) even under `IsPolyParamsCorrected` and simple roots of `P(z)`.

---

### 2. Local Discrepancies and Amended Results

### 2.1 Definition of `\gamma_j` and Simple Zeros of `P(z)` (equation (1.4), `main.tex:127`, `arXiv:2009.12854v1`)

- **Note**: Line 127 states `\gamma_j = -\frac{1}{n}(2bm\omega_j^{2m} + cm\omega_j^m)` (omitting `\omega_j^{-n}`) and claims all zeros of `P(z)` are simple. Without `\omega_j^{-n}`, `(a, b, c, d, n, m) = (1/3, 10/3, 5, 2, 5, 1)` satisfies `IsPolyParams` while `P(z) = \frac{1}{3}(z + 1)^3(z^2 - 3z + 6)` has a triple zero at `z = -1`.
- **Formal witnesses and repair** (`PolyClaims.lean`):
  - Disproof: `Papers.arxiv_2009_12854.polyP_simple_zeros_disproof`.
  - Repair (`gammaValCorrected` restoring `\omega_j^{-n}`, `IsPolyParamsCorrected`): `Papers.arxiv_2009_12854.polyP_simple_zeros_of_isPolyParamsCorrected` and joint non-vacuity `Papers.arxiv_2009_12854.polyP_corrected_nonvacuous`.

### 2.2 Factorization of `W(z) - \beta_j` (equations (1.5)–(1.7), `main.tex:129-133`, `arXiv:2009.12854v1`)

- **Note**:
  1. Under the literal `gammaVal`, `W(\omega) = \beta` fails (`Papers.arxiv_2009_12854.ratW_sub_beta_disproof`).
  2. Even with `gammaValCorrected` (restoring `\omega_j^{-n}`), equation (1.6) omits `\gamma_j` in the denominator and takes `\prod_{j=1}^m (z - \omega_j)^3` simultaneously in the numerator, which fails when `m \ge 2` because distinct roots `\omega_1, \dots, \omega_m` produce distinct values `a / \gamma_j^*`.
- **Formal witnesses and repair** (`PolyClaims.lean`):
  - Multi-root disproof (`m = 2`, `(1, 25, 42, 21, 7, 2)`): `Papers.arxiv_2009_12854.ratW_sub_beta_corrected_disproof`.
  - Repaired fixed-root triple-factorization for each fixed root `\omega`: `Papers.arxiv_2009_12854.ratW_sub_betaCorrected_eq`.

### 2.3 `Example 1.1` (`main.tex:146`, `arXiv:2009.12854v1`)

- **Note**: For `P(z) = z^5 - 1`, line 146 writes `S = \{1, \theta, \theta^2, \theta^3, \theta^5\}` with `\theta^5 = 1` instead of `\theta^4`, omitting `\theta^4`.
- **Formal witnesses and repair** (`Examples.lean`): `Papers.arxiv_2009_12854.exampleL146Theta_pow_four_notMem_literal`, `Papers.arxiv_2009_12854.literalSetL146_eq`, and corrected root set `Papers.arxiv_2009_12854.exampleL146Set_eq_roots` together with the verified sharing and non-identity properties of `exampleL146Fn`.

### 2.4 `Example 1.6` (`main.tex:165-167`, `arXiv:2009.12854v1`)

- **Note**: For `f(z) = e^z / (1 - \cos(i\pi z / p))` and `L(z, f) = 2f(z + 2ip) + f(z - 2ip) - f(z) = (-1 + 2e^{2ip} + e^{-2ip})f(z)`, choosing `p = n\pi` (`n \in \mathbb{Z}`) violates `p \ne 0` when `n = 0` and gives `e^{\pm 2ip} = 1` for every nonzero `n \in \mathbb{Z}`, yielding `L(z, f) = 2f(z)` rather than `f(z)`. (In `Example 1.4`, `main.tex:161` also writes `c` where `p` is the nonzero shift parameter.)
- **Formal witnesses and repair** (`Examples.lean`):
  - Disproofs: `Papers.arxiv_2009_12854.example14_zero_param_invalid`, `Papers.arxiv_2009_12854.example_1_4_disproof`.
  - Repair (`2e^{2ip} + e^{-2ip} = 2`, `p \ne 0`): `Papers.arxiv_2009_12854.example_1_4_repaired` and concrete witness `Papers.arxiv_2009_12854.example14WitnessP_spec`.

### 2.5 `Lemma 2.6` (`main.tex:238-246`, `arXiv:2009.12854v1`)

- **Note**: The proof (`main.tex:242`) asserts that `f, L` sharing `(\infty, k)` implies `F, G` share `(\infty, nk)` with no pole multiplicity `q \in (nk, nk + n)`, yielding coefficient `(nk + n - 1)`, and states that all poles of `F` and `G` are zeros of `V`. In fact, a pole of `f` of order `p` gives a pole of `F = W(f)` of order `(n - 2m)p` rather than `np`, and finite values of `f` at roots of `bz^{2m} + cz^m + d = 0` give denominator poles of `F` unrelated to poles of `f` or `L`.
- **Formal witnesses and repair** (`LemmasAux.lean`):
  - Pole-order discrepancy (`(a,b,c,d,n,m) = (1, 49, 24, 3, 8, 1)`, `f(z) = z^{-1}`, pole multiplicity `6 \in (0, 8)`): `Papers.arxiv_2009_12854.lemma_2_10_pole_order_discrepancy`.
  - Denominator-pole discrepancy: `Papers.arxiv_2009_12854.lemma_2_10_delta_pole_not_zero_of_V` exhibits a rational/linear pair `(f(z) = \delta + z, L(z) = 2 + z)` sharing `(\infty, k)` where `F = W(f)` has a denominator pole at `0` with `V(0) \ne 0` (noting that `F, G` do not share `(1, 2)` in that rational pair).
  - Amended bound replacing `(nk + n - 1)` by `(n - 2m)(k + 1) - 1`: `Papers.arxiv_2009_12854.lemma_2_10_repaired`, paired with joint non-vacuity witness `Papers.arxiv_2009_12854.lemma_2_10_repaired_nonvacuous` (`f(z) = -1 + \sqrt{10} e^{e^z}`, `L(z) = -1 + \sqrt{10} e^{-e^z}` sharing `(\infty, 0)` with `F, G` sharing `(1, 2)` and `V \not\equiv 0`).

### 2.6 `Lemma 2.7` (`main.tex:253-255`, `arXiv:2009.12854v1`)

- **Note**: The statement omits `\gcd(n, m) = 1`. Without coprimality, `(m, n, A, B) = (2, 6, 4, 3)` satisfies all stated hypotheses while `\Phi(h) = 4(h - 1)^4(h + 1)^4` has `-1 \ne 1` as a root of multiplicity `4`.
- **Formal witnesses and repair** (`LemmasPhi.lean`):
  - Disproofs: `Papers.arxiv_2009_12854.lemma_2_11_disproof`, `Papers.arxiv_2009_12854.lemma_2_11_literal_false`.
  - Repair adding `Nat.Coprime n m`: `Papers.arxiv_2009_12854.lemma_2_11_repaired`.

### 2.7 `Lemma 2.8` (`main.tex:256-258`, `arXiv:2009.12854v1`)

- **Note**: Without assuming that `F` (or `G`) has at least one pole, sharing `(\infty, 0)` holds vacuously for entire functions; `F(z) = e^z - 1` and `G(z) = 2 - 2e^{-z}` satisfy `V \equiv 0` while `F \not\equiv G`.
- **Formal witnesses and repair** (`LemmasAux.lean`):
  - Disproofs: `Papers.arxiv_2009_12854.lemma_2_12_disproof`, `Papers.arxiv_2009_12854.lemma_2_12_literal_false`.
  - Repair assuming `∃ z₀, 0 < poleMultiplicity F z₀`: `Papers.arxiv_2009_12854.lemma_2_12_repaired`.

## Module Map

| File | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2009_12854.lean` | Root umbrella re-exporting all submodules | — |
| `Papers/arxiv_2009_12854/Defs.lean` | Weighted sharing, counting functions, `L(z, f)`, `Remark 1.1`, `P`, `W`, `H`, `V` | `SharesValue`, `SharesSet`, `countingFnPred`, `countingFnTwo`, `diffMultCountingFn`, `IsSmallFunction`, `evalLinearDiffPoly`, `remark_1_1`, `polyP`, `ratW`, `gammaVal`, `gammaValCorrected`, `IsPolyParams`, `IsPolyParamsCorrected`, `fnH`, `fnV` |
| `Papers/arxiv_2009_12854/PolyClaims.lean` | Section 1 polynomial claims, disproofs, and repairs | `polyP_simple_zeros_disproof`, `polyP_simple_zeros_of_isPolyParamsCorrected`, `polyP_corrected_nonvacuous`, `ratW_sub_beta_disproof`, `ratW_sub_betaCorrected_eq`, `ratW_sub_beta_corrected_disproof` |
| `Papers/arxiv_2009_12854/Examples.lean` | Section 1 examples and `Example 1.6` disproof/repair | `exampleL146Set_eq_roots`, `exampleL146Fn_sharesSet`, `exampleL151Fn_not_finiteOrder`, `example11_eval`, `example12_eval`, `example13_eval`, `example_1_4_disproof`, `example_1_4_repaired`, `example14WitnessP_spec` |
| `Papers/arxiv_2009_12854/LemmasCore.lean` | Core Nevanlinna lemmas (`Lemmas 2.1, 2.2, 2.3, 2.4`) | `lemma_2_1`, `lemma_2_2`, `lemma_2_3`, `lemma_2_5` |
| `Papers/arxiv_2009_12854/LemmasPhi.lean` | `Lemma 2.7` disproof without coprimality and repaired proof | `phiPoly`, `lemma_2_11_disproof`, `lemma_2_11_literal_false`, `lemma_2_11_repaired` |
| `Papers/arxiv_2009_12854/LemmasAux.lean` | `Lemmas 2.6` and `2.8` discrepancy witnesses, disproofs, and repairs | `lemma_2_10_pole_order_discrepancy`, `lemma_2_10_delta_pole_not_zero_of_V`, `lemma_2_10_repaired`, `lemma_2_10_repaired_nonvacuous`, `lemma_2_12_disproof`, `lemma_2_12_literal_false`, `lemma_2_12_repaired` |
| `Papers/arxiv_2009_12854/Lemma28Witness.lean` | Counterexample parameters and entire witnesses surviving `IsPolyParamsCorrected` | `lem28ParamA`, `lem28Fn`, `lem28Shift`, `isPolyParamsCorrected_lem28`, `lem28_polyP_involution_eq`, `lem28_polyP_simple_zero` |
| `Papers/arxiv_2009_12854/Lemma28Disproof.lean` | Refutation of literal `Lemma 2.5` under `IsPolyParamsCorrected` and corrected `\beta_j` | `lem28_sharesSet_top`, `lem28_shares_one_inf`, `lem28_H_ne_zero`, `lemma_2_8_disproof`, `lemma_2_8_literal_false` |
| `Papers/arxiv_2009_12854/Lemma28Local.lean` | Root setup, Valiron equivalence, and local principal-part analysis for `Lemma 2.5` | `beta_inj_and_ne`, `exists_omega_and_beta`, `exists_denom_roots`, `ratW_comp_valiron`, `hTermL` |
| `Papers/arxiv_2009_12854/Lemma28Repaired.lean` | Repaired `Lemma 2.5` restoring the `2m` denominator-root terms | `ratW_comp_pole_at_f_pole`, `lemma_2_8_repaired` |
| `Papers/arxiv_2009_12854/Refutation.lean` | Infinite-order `n = 2m + 3` disproof under `IsPolyParamsCorrected` and non-vacuity witness | `theorem_1_1_without_finite_order_disproof`, `theorem_1_1_without_finite_order_disproof_higher_order`, `theorem_1_1_standing_hypotheses_nonvacuous` |
| `Papers/arxiv_2009_12854/Theorem11Mobius.lean` | Möbius reduction from `H \equiv 0` and Nevanlinna helpers | `mobius_of_fnH_eq_zero`, `false_of_nonconst_not_transcendental_six_ramified` |
| `Papers/arxiv_2009_12854/Theorem11RatW.lean` | Counting bounds for `W(f)` in Case 2 | `denPoly_roots_simple`, `ratW_characteristic_and_transcendental`, `ratW_pole_zero_formula`, `false_of_extra_small_value_F` |
| `Papers/arxiv_2009_12854/Theorem11Case1.lean` | Case 1 (eliminating `H \not\equiv 0` to derive `H \equiv 0`) of repaired `Theorem 1.1` | `theorem_1_1_case1_fnH_eq_zero`, `theorem_1_1_case1_fnH_eq_zero_entire` |
| `Papers/arxiv_2009_12854/Theorem11Case2.lean` | Case 2 (`H \equiv 0 \implies f \equiv L`) of repaired `Theorem 1.1` | `theorem_1_1_case2` |
| `Papers/arxiv_2009_12854/Theorem11.lean` | Repaired `Theorem 1.1`, repaired `Corollary 1.1`, and joint non-vacuity witnesses | `sharesSet_polyP_implies_sharesValue_ratW_one`, `isTranscendental_of_sharesSet_polyP`, `theorem_1_1_repaired`, `theorem_1_1_repaired_entire`, `corollary_1_1_repaired`, `corollary_1_1_repaired_entire`, `theorem_1_1_repaired_nonvacuous`, `corollary_1_1_repaired_nonvacuous` |

## Verification

- All exported Lean 4 modules compile cleanly with zero `sorry`s and zero warnings under Lean 4 `v4.36.0`.
- All exported declarations depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
