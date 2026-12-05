# Lean 4 Formalization of `arXiv:2011.07767`

Lean 4 (`v4.36.0`) formalization of Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda
Maji, *Generalization of five $q$-series identities of Ramanujan and unexplored weighted partition
identities* (`arXiv:2011.07767`, 2020; published in *The Ramanujan Journal* 58 (2022)).

## Source & Attribution

- **Title**: *Generalization of five q-series identities of Ramanujan and unexplored weighted partition identities*
- **Author(s)**: Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji
- **Copyright**: Copyright © 2020, 2022 Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07767 (`arXiv:2011.07767`, 2020); DOI: https://doi.org/10.1007/s11139-021-00529-1; *The Ramanujan Journal* 58 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2011.07767`, 2020). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, identity, weighted partition theorem, numerical example, and proof
argument in `main.tex` (`L1–3617`, up to `\end{document}`) is
formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
external axiomatized theorems or unproved conjecture assumptions.

Section 1's restatements of Ramanujan's Entries 3, 4, and 5 (`main.tex:152-170`) omit the
convergence bounds `|a| < 1, |b| < 1` (Entry 3), `|a q| < 1` (Entry 4), and `|a| < 1` (Entry 5).
Formal complex-analytic divergence counterexamples (`entry_3_diverges_without_norm_bounds`,
`entry_4_diverges_without_norm_bound`, `entry_5_diverges_without_norm_bound`) and exact repaired
theorems (`entry_3`, `entry_4`, `entry_5`) are proved under standard Lean axioms and documented in
[Formalization Notes](#formalization-notes).

## Module Inventory

### Reusable `PaperLib` Infrastructure

- `PaperLib/Analysis/QCalculus/HypergeomTransform.lean`:
  Heine's second and third ${}_2\phi_1$ transformations without auxiliary $\lVert b \rVert < 1$
  restrictions (`QCalculus.phi21_heine_second`, `QCalculus.phi21_heine_third`), ${}_3\phi_2$
  series summability (`QCalculus.summable_norm_phi32_term`, `QCalculus.summable_phi32_term`),
  and nonterminating complex witness (`QCalculus.phi21_heine_second_third_witness`), built on
  upstream `PaperLib/Analysis/QCalculus/ThreePhiTwo.lean` (`QCalculus.sum_qVandermonde_conv`,
  `QCalculus.sum_qSaalschutz_conv`, and Hall's `(III.9)` `QCalculus.phi32_hall_transform`).

### Paper Modules (`Papers.arxiv_2011_07767`)

- `Papers/arxiv-2011.07767.lean`: Root re-export of all 17 paper modules.
- `Papers/arxiv-2011.07767/Defs.lean`: Partition statistics (`partitionRank`, `partMult`,
  `secondSmallestPart`), restricted partition families (`compactPartitions`, `intervalPartitions`,
  `largestRepeatPartitions`, `doubleLargestPartitions`), weights (`omegaWeight`,
  `divisorTwoModFour`, `ffwWeight`), conjugation bijections, multiplicity-tuple equivalences
  (`equivLargestPartEq`), and real-interval power-series coefficient extraction
  (`eq_of_tsum_pow_eq_on_Ioo`).
- `Papers/arxiv-2011.07767/FiniteQSeries.lean`: Section 3 preliminaries `(3.1)`–`(3.4)` and
  `(3.6)` (`qBinomial_tsum`, `euler_qPochhammerInf_alt`, `vanHamme_finite_sum`,
  `heine_second_identity`, `shifted_finite_durfee_sum`, `andrews_finite_durfee_sum`).
- `Papers/arxiv-2011.07767/AndrewsRank.lean`: Section 3 `(3.5)` Andrews's finite bilinear rank
  identity (`andrews_finite_rank_bilinear`).
- `Papers/arxiv-2011.07767/HeineLimit.lean`: Section 4.3 `(4.5)` confluent Heine II limit
  (`madhya_heine_limit`), pole-clearing ratios, and uniform $q$-Pochhammer estimates.
- `Papers/arxiv-2011.07767/MainIdentities.lean`: Main Theorem 2.1 `(2.1)` (`theorem_2_1`,
  `summable_theorem_2_1_lhs`, `summable_theorem_2_1_rhs`) and analytic sequence helpers.
- `Papers/arxiv-2011.07767/DixitMaji.lean`: Theorem 1.1 `(1.11)`–`(1.12)` (`theorem_1_1_first`,
  `theorem_1_1_second`).
- `Papers/arxiv-2011.07767/BivariateAGL.lean`: Theorem 2.2 `(2.2)` (`theorem_2_2`) and Dixit--Maji
  `(1.13)` (`dixit_maji_one_var`).
- `Papers/arxiv-2011.07767/FFWIdentity.lean`: Andrews--Garvan--Liang `(1.10)`
  (`andrews_garvan_liang_ffw`).
- `Papers/arxiv-2011.07767/RankGenerating.lean`: Theorem 2.3 `(2.3)` (`theorem_2_3`), `rankCount`,
  and Dyson's rank generating function `(2.4)` (`rank_gen_function`).
- `Papers/arxiv-2011.07767/RamanujanEntries.lean`: Section 4.1 `d → 0` limit of Theorem 2.1
  (`dixit_maji_d_zero`, `dixit_maji_d_zero_div_q`), Entry 1 proofs and full-domain `(1.1)`
  (`entry_1_proof1`, `entry_1_proof2`, `entry_1`), Entries 3–5 (`entry_3`, `entry_4`,
  `entry_5`), Kluyver `(1.6)` (`kluyver_identity`), and Section 1 divergence counterexamples.
- `Papers/arxiv-2011.07767/EntryTwoDeriv.lean`: Section 4.3 `(4.1)`–`(4.3)`, `(4.6)`–`(4.7)`
  (`diff_thm_2_3_wrt_z`, `diff_thm_2_3_at_one`, `simplified_lhs_post_vanHamme`,
  `simplified_lhs_diff_at_one`, `simplified_rhs_diff_at_one`), and `entry_2_proof1` for
  `‖a * q‖ < 1`.
- `Papers/arxiv-2011.07767/EntryTwo.lean`: Section 4.4 `(4.8)`–`(4.12)`
  (`simplified_lhs_diff_c_at_one`, `simplified_rhs_diff_c_at_one`,
  `simplified_lhs_eq_rhs_diff_c_at_one`, `gen_uchimura_form2`, `gen_uchimura_identity`),
  `entry_2_proof2`, Uchimura `(1.7)` (`uchimura_identity`), and full-domain Entry 2 `(1.2)`
  (`entry_2`).
- `Papers/arxiv-2011.07767/MultiplicityQSeries.lean`: Multiplicity-tuple equivalences
  (`compactTupleEquiv`, `rankTupleEquiv`), geometric derivative identities, double-sum
  summability, and coefficient comparison bridges.
- `Papers/arxiv-2011.07767/DivisorTwoModFour.lean`: Specialization `(6.1)`
  (`agl_bivariate_d_neg_one`), `(6.2)` (`divisor_two_mod_four_qseries`), Glaisher's divisor
  parity identity (`glaisher_divisor_parity`), Theorem 2.6 `(2.7)` (`theorem_2_6`), and `n = 6`
  verification (`theorem_2_6_six`).
- `Papers/arxiv-2011.07767/DivisorOverpartition.lean`: Overpartition `(6.4)`
  (`overpartition_qseries`), Proposition 2.7 `(2.9)` (`proposition_2_7`, `proposition_2_7_four`,
  `proposition_2_7_zero_fails`), `(6.7)` (`odd_smallest_distinct_qseries`), and Proposition 6.1
  (`proposition_6_1`).
- `Papers/arxiv-2011.07767/BressoudSubbarao.lean`: Definition 1 (`opD`, `opI`, analytic bridges),
  Lemmas 5.1–5.3 (`part_imp_entry_4*`, `iter_opD_F0`, `iter_opI_F0`), Theorem 2.4 `(2.5)`
  (`theorem_2_4`), Bressoud--Subbarao `(1.8)`–`(1.9)` (`bressoud_subbarao`,
  `bressoud_subbarao_general*`), and Corollary 2.5 `(2.6)` (`corollary_2_5`).
- `Papers/arxiv-2011.07767/IntervalPartitions.lean`: Confluent limits `(6.9)`–`(6.10)`
  (`dixit_maji_c_zero`, `dixit_maji_c_zero_split`), Proposition 6.2 `(6.8)`
  (`proposition_6_2_poly`, `proposition_6_2`), and Theorem 2.8 `(2.10)` (`theorem_2_8`,
  `theorem_2_8_nine`, `theorem_2_8_fifteen`, `theorem_2_8_zero_fails`).

## Source Correspondence

| Compiled TeX Item | Location (`main.tex`) | Lean Declaration(s) |
| :--- | :--- | :--- |
| Standing `q`-Pochhammer setup | Sec 1 (`L128-133`) | `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf` |
| Entry 1 `(1.1)` | Sec 1 (`L140-144`), Sec 4 (`L643-663, L668-674`) | `entry_1`, `entry_1_proof1`, `entry_1_proof2` |
| Entry 2 `(1.2)` | Sec 1 (`L146-150`), Sec 4.3–4.4 (`L676-805, L811-888`) | `entry_2`, `entry_2_proof1`, `entry_2_proof2` |
| Entry 3 `(1.3)` | Sec 1 (`L152-156`) | `entry_3`, `entry_3_diverges_without_norm_bounds` |
| Entry 4 `(1.4)` | Sec 1 (`L159-163`) | `entry_4`, `entry_4_diverges_without_norm_bound` |
| Entry 5 `(1.5)` | Sec 1 (`L166-170`) | `entry_5`, `entry_5_diverges_without_norm_bound` |
| Kluyver `(1.6)` | Sec 1 (`L178-180`) | `kluyver_identity` |
| Uchimura `(1.7)` | Sec 1 (`L183-185`) | `uchimura_identity` |
| Partition notations | Sec 1 (`L188-216`) | `Nat.Partition.*`, `partitionRank`, `partMult`, `compactPartitions` |
| Bressoud--Subbarao `(1.8)`, `(1.9)` | Sec 1 (`L219-227`) | `bressoud_subbarao`, `bressoud_subbarao_general*` |
| Andrews--Garvan--Liang `(1.10)` | Sec 1 (`L236-243`) | `ffwWeight`, `andrews_garvan_liang_ffw` |
| Theorem 1.1 `(1.11)`, `(1.12)` | Sec 1 (`L249-258`) | `theorem_1_1_first`, `theorem_1_1_second` |
| Dixit--Maji `(1.13)` | Sec 1 (`L262-265`) | `dixit_maji_one_var` |
| Theorem 2.1 `(2.1)` | Sec 2 (`L272-279`), Sec 4 (`L600-640`) | `theorem_2_1`, `summable_theorem_2_1_{lhs,rhs}` |
| Theorem 2.2 `(2.2)` | Sec 2 (`L283-288`) | `theorem_2_2` |
| Theorem 2.3 `(2.3)` & `(2.4)` | Sec 2 (`L291-304`) | `theorem_2_3`, `rankCount`, `rank_gen_function` |
| Theorem 2.4 `(2.5)` | Sec 2 (`L388-392`), Sec 5 (`L1011-1067`) | `theorem_2_4` |
| Remark (integral `m`) | Sec 2 (`L404-407`) | `bressoud_subbarao_general` (`m : ℤ`) |
| Corollary 2.5 `(2.6)` | Sec 2 (`L409-413`) | `corollary_2_5` |
| Theorem 2.6 `(2.7)`–`(2.8)` & `n=6` | Sec 2.1 (`L449-477`), Sec 6 (`L1175-1179, L1210-1244`) | `omegaWeight`, `divisorTwoModFour`, `theorem_2_6`, `theorem_2_6_six` |
| Proposition 2.7 `(2.9)` & `n=4` | Sec 2.1 (`L483-502`), Sec 6 (`L1313-1360`) | `proposition_2_7`, `proposition_2_7_four`, `proposition_2_7_zero_fails` |
| Theorem 2.8 `(2.10)` & `n=9,15` | Sec 2.1 (`L504-544`), Sec 6.1 (`L1662-1699`) | `secondSmallestPart`, `doubleLargestPartitions`, `theorem_2_8*` |
| Remark (`D*(n)` vs `D(n)`) | Sec 2.1 (`L545-552`) | Prose complexity discussion of `(2.10)`, `(1.8)`, `(2.9)` |
| `(3.1)`–`(3.4)`, `(3.6)` | Sec 3 (`L564-596`) | `qBinomial_tsum`, `euler_qPochhammerInf_alt`, `vanHamme_finite_sum`, `heine_second_identity`, `andrews_finite_durfee_sum` |
| `(3.5)` Andrews finite rank | Sec 3 (`L586-590`) | `andrews_finite_rank_bilinear` |
| Hall `(III.9)` & Heine II | Sec 4 (`L601-612`), Sec 3 (`L580-585`) | `QCalculus.phi32_hall_transform` (`ThreePhiTwo`), `QCalculus.phi21_heine_second` |
| `d → 0` limit of Thm 2.1 | Sec 4.1 (`L644-648`) | `dixit_maji_d_zero`, `dixit_maji_d_zero_div_q` |
| `(4.1)`–`(4.7)` Entry 2 Proof 1 | Sec 4.3 (`L676-805`) | `diff_thm_2_3_wrt_z`, `diff_thm_2_3_at_one`, `simplified_lhs_post_vanHamme`, `madhya_heine_limit`, `simplified_lhs_diff_at_one`, `simplified_rhs_diff_at_one` |
| `(4.8)`–`(4.12)` & Remark | Sec 4.4 (`L811-895`) | `simplified_{lhs,rhs}_diff_c_at_one`, `simplified_lhs_eq_rhs_diff_c_at_one`, `gen_uchimura_form2`, `gen_uchimura_identity` |
| Definition 1 (`D`, `I`) | Sec 5 (`L903-908`) | `opD`, `opI`, `opD_eval_eq_mul_deriv`, `opI_eval_eq_intervalIntegral` |
| Lemmas 5.1–5.3 & Remark | Sec 5 (`L910-1067, L1088-1101`) | `part_imp_entry_4*`, `iter_opD_F0`, `iter_opI_F0` |
| `(6.1)`–`(6.2)` & Glaisher | Sec 6 (`L1138-1147, L1175-1179, L1210-1244`) | `agl_bivariate_d_neg_one`, `divisor_two_mod_four_qseries`, `glaisher_divisor_parity` |
| `(6.4)`, `(6.7)` & Prop 6.1 | Sec 6 (`L1313-1404`) | `overpartition_qseries`, `odd_smallest_distinct_qseries`, `proposition_6_1` |
| Prop 6.2 `(6.8)` & `(6.9)`–`(6.15)` | Sec 6.1 (`L1519-1651`) | `dixit_maji_c_zero*`, `intervalPartitions`, `proposition_6_2*` |
| Concluding Remarks | Sec 7 (`L2272-2285`) | Prose summary and open questions (complex `m`, bijective proofs) |

## Verification

Verified on Lean `v4.36.0` (`module` system) using scoped `lake build`,
`lake exe runLinter --no-build`, `lake exe module-system`, `lake exe axioms --module`, and the
repository hygiene and AST-inspection scripts under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, *Generalization of five
$q$-series identities of Ramanujan and unexplored weighted partition identities*,
`arXiv:2011.07767` (2020; published in *The Ramanujan Journal* 58 (2022), DOI
`10.1007/s11139-021-00529-1`, `main.tex`).

All statement repairs and divergence counterexamples below are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Statement Discrepancies (Missing Convergence Hypotheses in Section 1)

In Section 1 (`main.tex:152-170`), under the standing assumption
`|q| < 1` (`main.tex:128`), Ramanujan's Entries 3, 4, and 5 are restated with nonvanishing
conditions on the finite $q$-Pochhammer denominators alone, omitting the modulus bounds required
for the infinite series to converge. All three statements are minor repairable discrepancies
(corresponding to the bounds explicitly retained in Theorem 1.1 at `main.tex:250,254`):

1. **Entry 3 (`(1.3)`, `main.tex:152-156`)**:
   - *Compiled source statement*: "For $a \neq 0$, and $1 - b q^n \neq 0, \ n \ge 0$,
     $\sum_{n=1}^{\infty} \frac{(b/a)_n a^n}{(1 - q^n)(b)_n} = \sum_{n=1}^{\infty} \frac{a^n - b^n}{1 - q^n}$."
   - *Discrepancy*: Without `|a| < 1` and `|b| < 1` (compare Theorem 1.1 `(1.12)` at `c = 1` in
     `main.tex:254`, which supplies `|a| < 1` and `|b| < 1`), the right-hand series diverges and
     the identity fails even when `|q| < 1`, `a ≠ 0`, and `1 - b q^n ≠ 0` for all `n ≥ 0`.
   - *Counterexample*: `Papers.arxiv_2011_07767.entry_3_diverges_without_norm_bounds`
     (`Papers/arxiv-2011.07767/RamanujanEntries.lean`) proves at `(a, b, q) = (1/2, 2, 0)` that
     `‖q‖ < 1`, `a ≠ 0`, `∀ n : ℕ, 1 - b * q ^ n ≠ 0`, the right-hand side is not `Summable`,
     and the two `tsum` values differ (`3/2 * 2 = 3 ≠ 0`).
   - *Repair*: `Papers.arxiv_2011_07767.entry_3` establishes `(1.3)` under `‖q‖ < 1`, `‖a‖ < 1`,
     `‖b‖ < 1`, and `a ≠ 0`.

2. **Entry 4 (`(1.4)`, `main.tex:159-163`)**:
   - *Compiled source statement*: "For $1 - a q^n \neq 0, \ n \ge 1$,
     $\sum_{n=1}^{\infty} \frac{(-1)^{n-1} a^n q^{n(n+1)/2}}{(1 - q^n)(aq)_n} = \sum_{n=1}^{\infty} \frac{a^n q^n}{1 - q^n}$."
   - *Discrepancy*: Without `|a q| < 1`, the right-hand geometric series diverges while the
     left-hand series converges, so the identity fails even when `|q| < 1` and `1 - a q^k ≠ 0` for
     all `k ≥ 1`.
   - *Counterexample*: `Papers.arxiv_2011_07767.entry_4_diverges_without_norm_bound`
     (`Papers/arxiv-2011.07767/RamanujanEntries.lean`) proves at `(a, q) = (24, 1/16)` that
     `‖q‖ < 1`, `∀ k : ℕ, 1 ≤ k → 1 - a * q ^ k ≠ 0` (since `a q = 3/2 ≠ 1` and `a q^k ≤ 3/32 < 1`
     for `k ≥ 2`), the right-hand side is not `Summable`, and the two `tsum` values are unequal.
   - *Repair*: `Papers.arxiv_2011_07767.entry_4` establishes `(1.4)` under `‖q‖ < 1` and
     `‖a * q‖ < 1`.

3. **Entry 5 (`(1.5)`, `main.tex:166-170`)**:
   - *Compiled source statement*: "For $1 - a q^n \neq 0, \ n \ge 0$,
     $\sum_{n=1}^{\infty} \frac{a^n (q)_{n-1}}{(1 - q^n)(a)_n} = \sum_{n=1}^{\infty} \frac{n a^n}{1 - q^n}$."
   - *Discrepancy*: Without `|a| < 1`, both infinite series fail to converge even when `|q| < 1`
     and `1 - a q^n ≠ 0` for all `n ≥ 0`.
   - *Counterexample*: `Papers.arxiv_2011_07767.entry_5_diverges_without_norm_bound`
     (`Papers/arxiv-2011.07767/RamanujanEntries.lean`) proves at `(a, q) = (2, 0)` that
     `‖q‖ < 1` and `∀ n : ℕ, 1 - a * q ^ n ≠ 0`, while neither the left-hand series nor the
     right-hand series is `Summable`.
   - *Repair*: `Papers.arxiv_2011_07767.entry_5` establishes `(1.5)` under `‖q‖ < 1` and
     `‖a‖ < 1`.

### 2. Formalization and Notation Notes

- **Positive-integer convention for `\mathbb{N}`**: Throughout the paper, `\mathbb{N}` denotes
  the positive integers `{1, 2, 3, ...}` (the authors explicitly write `\mathbb{N} \cup \{0\}`
  for nonnegative integers at `main.tex:917,963,1020`, and clarify "given positive integer" right
  before Proposition 2.7 at `main.tex:482`). In Lean (`0 ∈ (ℕ : Type)`), theorems requiring a
  positive integer take explicit `(hn : 0 < n)` hypotheses:
  - `proposition_2_7` (`main.tex:483-489`), `theorem_2_6` (`main.tex:449-459`),
    `theorem_2_8` (`main.tex:504-512`), `proposition_6_1` (`main.tex:1365-1371`), and
    `theorem_2_4` / `bressoud_subbarao*` / `corollary_2_5` (`main.tex:388-413`).
  - Boundary verifications `proposition_2_7_zero_fails` (`overpartitionCount 0 = 1 ≠ 0`) and
    `theorem_2_8_zero_fails` (`0.divisors.card = 0 ≠ 1`) explicitly confirm that `0 < n` is
    necessary.
- **Dummy-variable typo in van Hamme's identity (`main.tex:573-577`)**: The compiled sentence
  before `(3.3)` reads `"For r ∈ \mathbb{N}"` although `r` is the summation index and `n` is the
  upper limit; `vanHamme_finite_sum` quantifies over `{n : ℕ}` over any field `K` satisfying
  `∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1`.
- **Nonvanishing / pole guards and removable singularities**:
  - Where ratios divide by `a`, `c`, `d`, `t`, `z`, `a * d - b`, or `(b; q)_n`, `(z * q; q)_n`,
    `(q; q)_n`, the corresponding Lean statements carry explicit nonvanishing guards (such as
    `a ≠ 0`, `c ≠ 0`, `d ≠ 0`, `a * d - b ≠ 0`, `b * q ^ k ≠ 1`, `1 - z * q ^ k ≠ 0`, or
    `t ≠ 0`).
  - In `proposition_6_2` (`main.tex:1519-1528`), `t ≠ 0` guards `(1 - 1 / t) ^ (ν_d(π) - 1)`,
    while `proposition_6_2_poly` supplies the cleared polynomial identity valid for all `t : ℂ`
    (used at `t = 1` to derive `theorem_2_8`).
  - In `rank_gen_function` (`main.tex:301-304`), the first equality `(2.4)` holds for `‖q‖ < 1`,
    `z ≠ 0`, `‖q / z‖ < 1`, and `∀ k ≥ 1, 1 - z * q ^ k ≠ 0`, and the Laurent expansion into
    `rankCount` assumes `‖z * q‖ < 1` so both geometric series converge absolutely.
  - In Sections 4.3–4.4 (`main.tex:676-805, 811-888`), both differentiation proofs of Entry 2
    (`entry_2_proof1` and `entry_2_proof2`) operate in the region `‖a * q‖ < 1` inherited from
    `z = 1` or `c = 1`, while `entry_2` extends Entry 2 `(1.2)` to the full domain `‖q‖ < 1`
    and `∀ k ≥ 1, 1 - a * q ^ k ≠ 0` by analytic continuation.
  - In Definition 1 (`main.tex:903-908`), the operator `I[f(a)] = \int_0^a (f(t)/t)\,dt` is
    defined on polynomials `f : Polynomial ℂ` (`opI`) so that `f(0) = 0` avoids the singularity
    at `t = 0`, verified analytically on real intervals via `opI_eval_eq_intervalIntegral`.
