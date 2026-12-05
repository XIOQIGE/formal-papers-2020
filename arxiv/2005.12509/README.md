# A Menon-type Identity concerning Dirichlet characters and a generalization of the gcd function

## Source & Attribution

- **Title**: *A Menon-type Identity concerning Dirichlet characters and a generalization of the gcd function*
- **Author(s)**: Arya Chandran, Neha Elizabeth Thomas, K Vishnu Namboothiri
- **Copyright**: Copyright © 2020 Arya Chandran, Neha Elizabeth Thomas, K Vishnu Namboothiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.12509 (`arXiv:2005.12509`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the entire compiled source `main.tex` (`arXiv:2005.12509`, 2020-05-25) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific definitions, lemmas, main theorems, and witnesses housed inside `namespace Papers.arxiv_2005_12509`:

- **Section 2 (preliminaries and Cohen's partition lemma)**: multiplicativity of Cohen's generalized gcd $(a, b)_s$ in both variables under coprimality, counterexamples showing failure of complete multiplicativity in the argument and multiplicativity in the order $s$, prime-power closed forms for Klee's totient $\Phi_s$ and the $s$-th power divisor count $\tau_s$, complete residue systems, $s$-reduced and minimal $s$-reduced residue systems, and Cohen's partition of $\{1 \le m \le n : (m, n)_s = 1\}$ into $\Phi_s(n)/\Phi_s(d)$ disjoint $s$-reduced systems modulo any $s$-th power divisor $d > 0$ of $n$.
- **Section 3 (prime-power character sums)**: shifted unit sums modulo $p^n$ for primitive (`lemma_l1`) and general-conductor (`lemma_l3`) Dirichlet characters, the prime-power shift decomposition (`menonCharSum_primePow_eq_sum_shifts`), the primitive prime-power evaluation (`theorem_1_primePow`), and the general prime-power evaluation (`lemma_l4`).
- **Sections 1 & 3 (main identities and $s = 1$ specializations)**: Chinese Remainder multiplicativity of the generalized Menon character sum (`menonCharSum_chineseRemainderProd`), the generalized Menon identity for primitive characters modulo an $s$-th power (`theorem_1`), the general conductor identity for $n = m^{qs}$ and conductor $d = m^{ts}$ with $1 \le t \le q$ (`theorem_2`), and the $s = 1$ Zhao–Cao specializations (`theorem_1_zhao_cao` and `theorem_2_zhao_cao_pow`).
- **Remarks and non-vacuity**: the principal-character counterexample at $q = 1, s = 2, r = 0, p = 2$ showing $\text{LHS} = 5 \ne 6 = \text{RHS}$, concrete primitive and imprimitive characters on prime-power and composite moduli ($4, 9, 16, 36, 64, 1296$), and joint satisfiability witnesses covering every branch of the section lemmas.

Where the paper uses $\mathbb{N}$ for positive integers $\mathbb{Z}_{\ge 1}$, the Lean statements either hold uniformly for all `n : ℕ` (such as `theorem_1` and `genGcd_mul_left_of_coprime`) or retain explicit positivity hypotheses (`1 ≤ s`, `1 ≤ m`, etc.) matching the paper's convention and guarding natural-number division.

## Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module / Declarations |
|:--- |:--- |:--- |
| Sec. 2 (lines 107–109, 171) | Coprime multiplicativity of $(a,b)_s$ | `Preliminaries.lean`: `genGcd_mul_left_of_coprime`, `genGcd_mul_right_of_coprime` |
| Sec. 2 (line 111) | Non-complete multiplicativity & order non-multiplicativity | `Preliminaries.lean`: `exists_genGcd_not_completely_multiplicative_left`, `exists_genGcd_not_multiplicative_order` |
| Sec. 2 (line 124) | Complete, $s$-reduced, and minimal $s$-reduced residue systems | `Preliminaries.lean`: `IsCompleteResidueSystem`, `IsSReducedSystem`, `IsMinimalSReducedSystem` |
| Sec. 2 (lines 128–135, `\ref{l2}`) | Prime-power formulas & Cohen's partition lemma | `Preliminaries.lean`: `kleeTotient_primePow_of_le`, `powDivisorCount_primePow_mul`, `sReduced_partition_of_pow_dvd`, `sum_filter_genGcd_eq_mul_sum_of_pow_dvd` |
| Sec. 3 (line 140, `\ref{l1}`) | Shifted unit sum for primitive characters mod $p^n$ | `Lemmas.lean`: `lemma_l1` |
| Sec. 3 (lines 185–207) | Prime-power shift reduction & primitive prime-power case | `Lemmas.lean`: `menonCharSum_primePow_eq_sum_shifts`, `theorem_1_primePow` |
| Sec. 3 (line 212, `\ref{l3}`) | Shifted unit sum for general conductor $p^l$ | `Lemmas.lean`: `lemma_l3` |
| Sec. 3 (line 234, `\ref{l4}`) | Prime-power Menon sum $(q - r + 1)\Phi_s(p^a)$ | `Lemmas.lean`: `lemma_l4` |
| Sec. 3 (lines 170–183) | CRT multiplicativity of `menonCharSum` | `Main.lean`: `menonCharSum_chineseRemainderProd` |
| Sec. 1 & 3 (line 85, `\ref{theo1}`, line 209) | Primitive $s$-th power identity & $s=1$ Zhao–Cao corollary | `Main.lean`: `theorem_1`, `theorem_1_zhao_cao` |
| Sec. 1 & 3 (line 92, `\ref{theo2}`, line 283) | General conductor identity & $s=1$ Zhao–Cao corollary | `Main.lean`: `theorem_2`, `theorem_2_zhao_cao_pow` |
| Sec. 3 (lines 280–282, 295–297) | Principal-character counterexample ($q=1,s=2,r=0,p=2$) & non-vacuity | `Witnesses.lean`: `remark_counterexample_*`, `quadCharFour`, `quarticCharSixteen`, `cubicCharNine`, `primCharThirtySix`, `imprimChar1296`, `exists_lemma_*` |
| Top-level umbrella | Re-export of all four modules | `Papers/arxiv_2005_12509.lean` |

## Foundations Reused

- `PaperLib.NumberTheory.CohenRamanujan.Basic`: `Nat.genGcd`, `ArithmeticFunction.kleeTotient` ($\Phi_s$), `ArithmeticFunction.powDivisorCount` ($\tau_s$), and their core divisibility and multiplicativity theorems.
- `PaperLib.NumberTheory.DirichletCharacter.Decomposition`: `DirichletCharacter.chineseRemainderProd`, `DirichletCharacter.chineseRemainderMulEquiv`, and `conductor_chineseRemainderProd` / `isPrimitive_chineseRemainderProd_iff`.
- `PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount`: `DirichletCharacter.exists_isPrimitive_complex_iff_mod_four_ne_two`.
- `TauCeti.Data.Nat.ExactDivisor` & `TauCeti.NumberTheory.DirichletCharacter.Basic`: `TauCeti.Nat.IsExactDivisor`, `TauCeti.Nat.prodPrimePow`, `DirichletCharacter.exists_alt_unit_in_coset_with_char_separation`, `DirichletCharacter.apply_eq_one_of_conductor_dvd`, `DirichletCharacter.sum_range_eq_zero_of_ne_one`, and prime-power primitivity criteria.
- `Mathlib`: `DirichletCharacter`, `MulChar`, `ZMod.chineseRemainder`, `ArithmeticFunction.totient`, and `ArithmeticFunction.sigma`.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2005_12509'
lake exe axioms --module 'Papers.arxiv_2005_12509'
```
