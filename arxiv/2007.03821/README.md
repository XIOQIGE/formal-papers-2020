# Run Distribution Over Flattened Partitions (`arXiv:2007.03821v1`)

Lean 4 formalization of O. Nabawanda, F. Rakotondrajao, and A. S. Bamunoba, *"Run Distribution Over Flattened Partitions"* (`arXiv:2007.03821v1`, 2020).

## Formalization Notes

Discrepancies identified when formalizing O. Nabawanda, F. Rakotondrajao, and A. S. Bamunoba, *"Run Distribution Over Flattened Partitions"* (`arXiv:2007.03821v1`, `main.tex`). Each item below cites the compiled source location in `arXiv:2007.03821v1`, proves a Lean 4 counterexample under the source's stated hypotheses, and documents the proved repair under standard Lean axioms.

---

### 1. Table 2 (, Section 1, `main.tex:166`)

- **Source statement**: For $s = 2$ and $n = 7$, Table  reports $f_{7, 3}^{(2)} = 106$ and $f_{7, 4}^{(2)} = 14$.
- **Note**: Using $f_{n+2, k}^{(2)} = \sum_{i=1}^{n} \binom{n}{i} f_{n+1-i, k-1}$ at $n = 5$ (and Table 1 values $f_{5,2} = 11, f_{4,2} = 4, f_{3,2} = 1, f_{5,3} = 3$):
  - $f_{7, 3}^{(2)} = 5 \cdot 11 + 10 \cdot 4 + 10 \cdot 1 = 105 \neq 106$;
  - $f_{7, 4}^{(2)} = 5 \cdot 3 = 15 \neq 14$.
  (Notice that the errors $+1$ and $-1$ cancel in the $n = 7$ row sum $31 + 105 + 15 = 151 = B_6 - B_5$.)
- **Formal verification**: `Papers.arxiv_2007_03821.table2_vals` in [FirstSDiffRuns.lean](Papers/arxiv_2007_03821/FirstSDiffRuns.lean) proves all 15 entries of Table  together with `flattenedDiffCount 2 7 3 = 105`, `flattenedDiffCount 2 7 4 = 15`, `flattenedDiffCount 2 7 3 ≠ 106`, and `flattenedDiffCount 2 7 4 ≠ 14`.

### 2. Table 3 (, Section 1, `main.tex:183`)

- **Source statement**: For $s = 3, n = 8, k = 4$, Table  reports $f_{8, 4}^{(3)} = 139$.
- **Note**: By the one-step recurrence for $s = 3$ at $n = 5$ ($5 + 2 + 1 = 8$),
  $$f_{8, 4}^{(3)} = \binom{5}{1} f_{6, 3}^{(2)} + \binom{5}{2} f_{5, 3}^{(2)} = 5 \cdot 22 + 10 \cdot 3 = 140 \neq 139.$$
- **Formal verification**: `Papers.arxiv_2007_03821.table3_vals` in [FirstSDiffRuns.lean](Papers/arxiv_2007_03821/FirstSDiffRuns.lean) proves all 11 entries of Table  together with `flattenedDiffCount 3 8 4 = 140` and `flattenedDiffCount 3 8 4 ≠ 139`.

### 3. Ordinary Generating Function of $a_n$ (Corollary to Proposition , Section 2.1, `main.tex:222-224`)

- **Source statement**: States that the maximal run-count sequence $a_n$ ($a_0 = 0, a_1 = 1$, $a_n = a_{n-2} + 1$ for $n \ge 2$) has ordinary generating function $Y(x) = \sum_{n=0}^{\infty} a_n x^n = \frac{1}{(1-x)^2(1+x)}$.
- **Note**: Since $a_0 = 0$ and $a_1 = 1$, the expansion of $\frac{1}{(1-x)^2(1+x)} = 1 + x + 2x^2 + 2x^3 + \cdots$ shifts the sequence by one power of $x$ (having constant term $1 \neq 0 = a_0$). The true generating function omits no factor of $x$:
  $$Y(x) = \sum_{n=0}^{\infty} a_n x^n = \frac{x}{(1-x)^2(1+x)}.$$
- **Counterexample**: `maxFlattenedRunsOgf_ne_source_inv` in [Recurrences.lean](Papers/arxiv_2007_03821/Recurrences.lean) proves `maxFlattenedRunsOgf ℚ ≠ ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X))⁻¹`.
- **Formalization**: `one_sub_sq_mul_one_add_mul_maxFlattenedRunsOgf`, `maxFlattenedRunsOgf_eq`, and `maxFlattenedRunsOgf_eq_inv` in [Recurrences.lean](Papers/arxiv_2007_03821/Recurrences.lean) prove `(1 - X)^2 * (1 + X) * Y = X` and `Y = X * ((1 - X)^2 * (1 + X))⁻¹`.

### 4. Lower Bound $k = 1$ in Corollary  (Section 2.1, `main.tex:275-279`)

- **Source statement**: Asserts that for all integers $n$ and $k$ with $1 \le k < n$,
  $$k f_{n, k} = \sum_{m=1}^{n-2} \left(\binom{n}{m} - 1\right) f_{m, k-1}.$$
- **Note**: The proof invokes Theorem  (`\eqref{mum1}`), which holds for $k \ge 2$. At $k = 1$, for every $n \ge 2$, the left-hand side equals $1 \cdot f_{n, 1} = 1$, whereas every term on the right-hand side contains $f_{m, 0} = 0$ (for $m \ge 1$), making the right-hand side $0$.
- **Counterexample**: `not_cor_uu_at_one` (for all $n \ge 2$) and `not_cor_uu_at_two_one` (specifically $n = 2, k = 1$) in [Recurrences.lean](Papers/arxiv_2007_03821/Recurrences.lean).
- **Formalization**: `mul_flattenedCount_eq_sum` in [Recurrences.lean](Papers/arxiv_2007_03821/Recurrences.lean) proves the identity for all $2 \le k \le n$ (removing the spurious $k = 1$ case and extending the upper bound to $k = n$).

### 5. Multi-Run Recurrence in Theorem  (Section 3 , `main.tex:359-363`)

- **Source statement**: For all integers $s, k, n$ with $1 \le s \le k < n$, states
  $$f_{n+s, k}^{(s)} = \sum_{i_1, \dots, i_s \ge 1} \binom{n}{i_1}\binom{n - i_1}{i_2}\cdots\binom{n - \sum_{j=1}^{s-1} i_j}{i_s} f_{n - \sum_{j=1}^s i_j,\, k - s}.$$
- **Note**: There are two intertwined issues:
  1. Selecting the remaining elements of the first $s$ runs fixes $n - \sum_{j=1}^{s-1} i_j$ elements before the $s$-th run; when splitting out the $s$-th run alone (without shifting the $(s+1)$-st integer), one uses Theorem  on $m + 1$ elements where $m = n - \sum_{j=1}^{s-1} i_j$, which carries $\binom{m}{i_s} - 1$ rather than $\binom{m}{i_s}$ (because the consecutive block $\{2, \dots, i_s + 1\}$ fails to create a descent).
  2. When $k = s$, Theorem  does not apply because the remaining flattened partition has $1$ run rather than $\ge 2$ runs.
- **Counterexamples**: Both counterexamples in [FirstSDiffRuns.lean](Papers/arxiv_2007_03821/FirstSDiffRuns.lean) satisfy $1 \le s \le k < n$:
  - `source_ppp_false_s1`: at $(s, n, k) = (1, 3, 2)$, $f_{4, 2}^{(1)} = 4 \neq 6$.
  - `source_ppp_false_s2`: at $(s, n, k) = (2, 4, 3)$, $f_{6, 3}^{(2)} = 22 \neq 36$.
- **Repairs**: In [FirstSDiffRuns.lean](Papers/arxiv_2007_03821/FirstSDiffRuns.lean):
  - Iterating the one-step recurrence `flattenedDiffCount_succ` yields the $(s - 1)$-fold form valid for all $1 \le s \le k$ and $n \in \mathbb{N}$:
    $$f_{n+s, k}^{(s)} = \sum_{\substack{i_1, \dots, i_{s-1} \ge 1 \\ \sum i_j \le n}} \binom{n}{i_1}\cdots\binom{n - \sum_{j=1}^{s-2} i_j}{i_{s-1}} f_{n - \sum_{j=1}^{s-1} i_j + 1,\, k - s + 1}$$
    (`flattenedDiffCount_add_eq_iteratedChooseSum`, `flattenedDiffCount_add_eq_tuple_sum`).
  - For $1 \le s < k$, expanding the last factor via Theorem  gives the $s$-fold `- 1` form:
    $$f_{n+s, k}^{(s)} = \sum_{\substack{i_1, \dots, i_{s-1} \ge 1 \\ \sum i_j \le n}} \binom{n}{i_1}\cdots\binom{n - \sum_{j=1}^{s-2} i_j}{i_{s-1}} \sum_{i_s = 1}^{m - 1} \left(\binom{m}{i_s} - 1\right) f_{m - i_s,\, k - s}$$
    where $m = n - \sum_{j=1}^{s-1} i_j$ (`flattenedDiffCount_add_eq_iteratedChooseSum_sub_one`, `flattenedDiffCount_add_eq_tuple_sum_sub_one`).

### 6. Differential Form in Theorem  (Section 3 , `main.tex:368-395`)

- **Source statement**: States $\frac{\partial^s F^{[s]}(x, u)}{\partial u^s} = \bigl(x(\exp(u) - 1)\bigr)^s F(x, u)$ (`\eqref{ddw}`, `main.tex:370`), while writing $F^{[s]}(x, u) = \sum_{n=1}^{\infty} \sum_{k \ge 1} f_{n+s, k}^{(s)} x^k \frac{u^n}{n!}$ in the proof (`main.tex:375`).
- **Note**: Because Eq. `\eqref{ppp}` miscounted the $s$-th factor, summing it produced an extra factor of $x(e^u - 1)$ and $F(x, u)$ in place of $\partial F(x, u) / \partial u$. In addition, the proof's shifted sum in `main.tex:375` already shifts the index by $s$ (matching $\partial^s F^{[s]} / \partial u^s$ aside from the $n = 0$ term at $s = 1$), yet `main.tex:386` sets $L = \sum_{n \ge 1} f_{n+s}^{(s)}(x) u^n / n! = \partial^s F^{[s]} / \partial u^s$. For the unshifted bivariate exponential generating function
  $$F^{[s]}(x, u) = \sum_{n \ge 0} \sum_{k \ge 0} f_{n, k}^{(s)} x^k \frac{u^n}{n!},$$
  the true differential identity for all $s \ge 1$ is
  $$\frac{\partial^s F^{[s]}(x, u)}{\partial u^s} = \bigl(x(e^u - 1)\bigr)^{s-1} \frac{\partial F(x, u)}{\partial u} = \bigl(x(e^u - 1)\bigr)^{s-1} x \exp\bigl(x(e^u - 1) + u(1 - x)\bigr).$$
- **Counterexamples**: All six combinations below have counterexamples formalized in [FirstSDiffRunsEgf.lean](Papers/arxiv_2007_03821/FirstSDiffRunsEgf.lean):
  - Literal shifted series `flattenedDiffShiftedEgf` (`main.tex:375`): `source_ddw_shifted_false_s1` ($s = 1$), `source_ddw_shifted_false_s2` ($s = 2$).
  - Unshifted `flattenedDiffEgf` with Section 2.2 $F(x, u)$ (`flattenedEgf`, $n \ge 1$): `source_ddw_false_s1` ($s = 1$), `source_ddw_false_s2` ($s = 2$).
  - Unshifted `flattenedDiffEgf` with Section 1 $F(x, u)$ (`PowerSeries.egf (flattenedRunPoly ℚ)`, $n \ge 0$): `source_ddw_n0_false_s1` ($s = 1$), `source_ddw_n0_false_s2` ($s = 2$).
- **Repairs**: Proved both as formal bivariate power series in `(Polynomial A)⟦X⟧` and as real-analytic functions on $\mathbb{R}$ in [FirstSDiffRunsEgf.lean](Papers/arxiv_2007_03821/FirstSDiffRunsEgf.lean):
  `iterate_derivative_flattenedDiffEgf`, `iterate_derivative_flattenedDiffEgf_closed`, `evalY_iterate_derivative_flattenedDiffEgf`, `evalY_iterate_derivative_flattenedDiffEgf_closed`, and `iteratedDeriv_flattenedDiffAnalyticEgf`.

---

*Indexing convention note (not a formalization note)*: Section 1 (`main.tex:151`) defines $F(x, u)$ starting at $n \ge 0$ (constant term $1$), whereas Section 2.2 (`main.tex:308`) starts at $n \ge 1$ (constant term $0$). Both series share identical derivative $\partial F / \partial u$ (`egf_flattenedRunPoly_eq` in [GeneratingFunction.lean](Papers/arxiv_2007_03821/GeneratingFunction.lean)).

## Source & Attribution

- **Title**: *Run Distribution Over Flattened Partitions*
- **Author(s)**: O. Nabawanda, F. Rakotondrajao, A. S. Bamunoba
- **Copyright**: Copyright © 2020 O. Nabawanda, F. Rakotondrajao, A. S. Bamunoba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.03821 (`arXiv:2007.03821v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target source**: `main.tex` (`arXiv:2007.03821v1`, Sections 1–4).
- **Namespace**: All Lean 4 declarations reside strictly inside `namespace Papers.arxiv_2007_03821`.
- **Source statement repairs**: Every valid definition, example, bijection, recurrence, and generating-function theorem of `arXiv:2007.03821v1` is formalized verbatim or in stronger generality; the six statement/table discrepancies identified during formalization (the OGF of `a_n`, the `k = 1` boundary of Corollary , entries `(7, 3)` and `(7, 4)` of Table , entry `(8, 4)` of Table , Theorem , and Theorem ) are accompanied by compiling counterexamples to the source wording and proved adjusted formulations in `## Formalization Notes`.

## Canonical Mathematical Carriers

- **Permutations & run statistics**: `Equiv.Perm (Fin n)` with `Equiv.Perm.IsDescentAt`, `Equiv.Perm.descentSet`, `Equiv.Perm.descentCount`, `Equiv.Perm.IsAscentAt`, `Equiv.Perm.ascentSet`, `Equiv.Perm.rminSet`, `Equiv.Perm.standardize`, `Equiv.Perm.blockStandardize`, and `Nat.eulerianNumber` (`PaperLib.Combinatorics.Derangements.Excedance`, `PaperLib.Combinatorics.PermutationPattern.RecordStatistics`).
- **Set partitions & Bell numbers**: `Finpartition (Finset.univ : Finset (Fin n))` and `Nat.bell` (`Mathlib.Order.Partition.Finpartition`, `TauCeti.Order.Partition.Finpartition`, `PaperLib.Combinatorics.Enumerative.Twelvefold`).
- **Formal & real-analytic generating series**: `PowerSeries` (`Polynomial A⟦X⟧`), `PowerSeries.egf`, `PowerSeries.evalY`, `PowerSeries.eq_of_mul_derivative_eq_linear` (`PaperLib.Combinatorics.Analytic.CompositionalEgf`), and `PowerSeries.IsEntire`, `PowerSeries.evalAt`, `OnOpenDisc.hasDerivAt_evalAt` (`PaperLib.Combinatorics.Analytic.SaddlePoint`, `TauCeti.RingTheory.PowerSeries.Entire.Eval`).

## Module Map & Result Correspondence

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2007_03821.lean](Papers/arxiv_2007_03821/) | Umbrella export | Publicly imports all 9 formalization leaves |
| [Defs.lean](Papers/arxiv_2007_03821/Defs.lean) | Sec. 1 & 2.1: runs, flattened partitions, `a_n`, `C_{n,k}`, `K_{n,k}`, `L_{n,k}`, Remark  | `IsRunStartAt`, `runCount`, `runStartOf`, `IsFlattened`, `flattenedPermsRuns`, `flattenedCount`, `maxFlattenedRuns`, `lt_of_isRunStartAt_of_apply_lt`, `two_mul_runCount_le_add_one`, `cSet`, `kSet`, `lSet`, `disjoint_kSet_lSet`, `kSet_union_lSet_eq` |
| [PermOps.lean](Papers/arxiv_2007_03821/PermOps.lean) | Prefix-run splitting and maximum-insertion machinery | `initRunSubset`, `prefixCombine`, `secondRunStart`, `insertMaxAt`, `eraseMax` |
| [BeyeneMantaci.lean](Papers/arxiv_2007_03821/BeyeneMantaci.lean) | Sec. 2.1: Cor. , Prop. , `n=5, k=2` examples | `cSetEquiv`, `card_cSet_eq`, `beyeneMantaciEquiv`, `card_lSet_eq_card_cSet`, `card_lSet_eq`, `cSet_five_two_eq`, `lSet_five_two_eq` |
| [TwoRunsRecurrence.lean](Papers/arxiv_2007_03821/TwoRunsRecurrence.lean) | Sec. 2.1: Thm.  / `\eqref{oli}` | `card_same_first_run_eq`, `card_diff_first_run_eq`, `flattenedCount_succ_succ` |
| [GeneratingFunction.lean](Papers/arxiv_2007_03821/GeneratingFunction.lean) | Sec. 1 & 2.2: `F(x, u)`, Thm.  / `\eqref{gg}` | `flattenedRunPoly`, `flattenedEgf`, `egf_flattenedRunPoly_eq`, `derivative_derivative_flattenedEgf`, `derivative_flattenedEgf`, `evalY_derivative_flattenedEgf`, `flattenedAnalyticEgf`, `hasDerivAt_flattenedAnalyticEgf`, `deriv_flattenedAnalyticEgf_factored` |
| [Recurrences.lean](Papers/arxiv_2007_03821/Recurrences.lean) | Sec. 1 & 2.1: examples, Thm. , Prop.  & OGF, Thm. , Thm. , Cor. , Eulerian col. `k=2` (`A000295`), Table  | `perm526134_*`, `perm1246357_*`, `perm139278456_*`, `perm139456287`, `flattenedCount_eq_sum_sub_one`, `example_thm4_six_three`, `maxFlattenedRuns_succ_succ`, `maxFlattenedRuns_cast_eq`, `maxFlattenedRunsOgf_eq`, `maxFlattenedRunsOgf_ne_source_inv`, `card_kSet_eq`, `kSet_five_two_eq`, `flattenedCount_eq_mul_add_mul`, `mul_flattenedCount_eq_sum`, `not_cor_uu_at_one`, `flattenedCount_two_eq_eulerianNumber`, `table_t1_values` |
| [PartitionBijection.lean](Papers/arxiv_2007_03821/PartitionBijection.lean) | Sec. 1 & 4: Prop. (`P_n ≃ F_{n+1}`), Bell count `B_n`, Ex. , , Thm., `A124324` | `partitionToFlattened`, `flattenedToPartition`, `partitionEquivFlattened`, `card_flattenedPerms_succ`, `sum_flattenedCount_succ_eq_bell`, `card_parts_gt_one_iff_runCount`, `card_finpartition_filter_nonsingleton_eq`, `partitionEquivFlattened_exampleP5`, `partitionEquivFlattened_symm_exampleSigma6` |
| [FirstSDiffRuns.lean](Papers/arxiv_2007_03821/FirstSDiffRuns.lean) | Sec. 1 & 3: `f_{n,k}^{(s)}`, Tables –, Thm.  | `FirstSDiffRuns`, `flattenedDiffRuns`, `flattenedDiffCount`, `flattenedDiffCount_succ`, `iteratedChooseSum`, `flattenedDiffCount_add_eq_iteratedChooseSum`, `flattenedDiffCount_add_eq_iteratedChooseSum_sub_one`, `source_ppp_false_s1`, `source_ppp_false_s2`, `table2_vals`, `table3_vals` |
| [FirstSDiffRunsEgf.lean](Papers/arxiv_2007_03821/FirstSDiffRunsEgf.lean) | Sec. 3: `F^{[s]}(x, u)`, Thm.  / `\eqref{ddw}` | `flattenedDiffRunPoly`, `flattenedDiffEgf`, `flattenedDiffShiftedEgf`, `iterate_derivative_flattenedDiffEgf`, `iterate_derivative_flattenedDiffEgf_closed`, `evalY_iterate_derivative_flattenedDiffEgf_closed`, `flattenedDiffAnalyticEgf`, `iteratedDeriv_flattenedDiffAnalyticEgf`, `source_ddw_shifted_false_s1`, `source_ddw_false_s1`, `source_ddw_n0_false_s1` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2007_03821'
lake exe axioms --module 'Papers.arxiv_2007_03821'
```
