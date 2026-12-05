# Formalization of `arXiv:2001.00865v1`

## Source & Attribution

- **Title**: *The rank of the 2-class group of some fields with large degree*
- **Author(s)**: Mohamed Mahmoud Chems-Eddin
- **Copyright**: Copyright © 2020 Mohamed Mahmoud Chems-Eddin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.00865 (`arXiv:2001.00865v1`); DOI: https://doi.org/10.1142/S1005386722000141; *Algebra Colloquium* 29(2):181–188 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Mohamed Mahmoud Chems-Eddin, *"The rank of the 2-class group of some fields with large degree"* (`arXiv:2001.00865v1`), covering the $2$-class group rank $\mathrm{rk}_2(\mathrm{Cl}(L_{n,d}))$ of the relative quadratic fields $L_{n,d} = \mathbb{Q}(\zeta_{2^n}, \sqrt{d})$ for square-free integers $d$ whose prime divisors lie in $\{ \pm 3 \pmod 8, \pm 7 \pmod{16} \}$.

All definitions and theorems in `Papers.arxiv_2001_00865` (and the supporting `PaperLib/` modules on which they depend) are proved unconditionally under **standard Lean axioms** (`[propext, Classical.choice, Quot.sound]`).

One statement discrepancy was identified in the $k \equiv 9 \pmod{16}$ case of Lemma 7 (`main.tex:501` in `arXiv:2001.00865v1`): Lemma 7 is formalized in repaired form (`lemma7_hilbertSym_mod16_seven_repaired`), accompanied by an explicit compiling counterexample (`lemma7_k9_counterexample`); see [Formalization Notes](#formalization-notes). Theorem 3 (Appendix Theorem, `thm_appendix`) remains true and is proved using the repaired Lemma 7.

## Module Map

- [Defs.lean](Papers/arxiv_2001_00865/Defs.lean): Canonical carriers `KField n` ($K_n = \mathbb{Q}(\zeta_{2^n})$), `KPlus n` ($K_n^+$), `LField n d` ($L_{n,d} = K_n(\sqrt{d})$), cyclotomic units `xiUnit` ($\xi_{k,n}$), Hilbert norm residue symbols `hilbertSym`, quartic residue symbols `quarticResidueTwo` ($(2/p)_4$), Washington's cyclotomic unit generation (Lemma 2), and Gras's ambiguous class formula (Lemma 3).
- [Tower.lean](Papers/arxiv_2001_00865/Tower.lean): Construction of `baseFieldTower d` ($\mathbb{Q}(\sqrt{d}, \sqrt{-1})$), verification that $\sqrt{2} \notin \mathbb{Q}(\sqrt{d}, \sqrt{-1})$ for odd square-free $d$, identification of $L_{r+2,d}$ with the $r$-th layer of the cyclotomic $\mathbb{Z}_2$-extension, and Lemma 1 (Fukuda's stabilization theorem).
- [Decomposition.lean](Papers/arxiv_2001_00865/Decomposition.lean): Two-power multiplicative orders in $(\mathbb{Z}/2^n\mathbb{Z})^\times$, Propositions 1 and 2, Remark 2, Lemma 4 (ramified primes of $L_{n,d}/K_n$), ramified place counts, and Remark 1 (local-global unit norm criterion via Hilbert symbols).
- [Symbols.lean](Papers/arxiv_2001_00865/Symbols.lean): Canonical cyclotomic tower embeddings `twoPowCyclotomicHom`, norm formulas for $\zeta_{2^n}$, $1 - \zeta_{2^n}^k$, and $\xi_{k,n}$, inert-prime norm transfer for Hilbert symbols, and Lemmas 5 and 6.
- [MainResults.lean](Papers/arxiv_2001_00865/MainResults.lean): Theorems 1 (`thm_main`) and 2 (`thm_3`).
- [Appendix.lean](Papers/arxiv_2001_00865/Appendix.lean): Repaired Lemma 7 (`lemma7_hilbertSym_mod16_seven_repaired`), counterexample at $n = 5$, $p = 7$, $k = 9$ (`lemma7_k9_counterexample`), and Theorem 3 (Appendix Theorem, `thm_appendix`).
- [Formalization Notes](#formalization-notes): Mathematical analysis and verification details for the Lemma 7 erratum at `main.tex:501`.

## Paper-to-Lean Correspondence

| Paper Item (`main.tex` in `arXiv:2001.00865v1`) | Lean Declaration (`Papers.arxiv_2001_00865`) | Module |
| --- | --- | --- |
| Introduction ($\mathbb{Z}_2$-tower identification, `main.tex:95-97`) | `nonempty_LField_algEquiv_zpLayer`, `twoRank_LField_eq_zpLayer` | [Tower.lean](Papers/arxiv_2001_00865/Tower.lean) |
| Lemma 1 (`main.tex:133-141`) | `lemma1_fukuda_LField` | [Tower.lean](Papers/arxiv_2001_00865/Tower.lean) |
| Lemma 2 (`main.tex:148-156`) | `lemma2_cyclotomicUnits`, `unitGroup_KField_eq_closure_of_le_five` | [Defs.lean](Papers/arxiv_2001_00865/Defs.lean) |
| Lemma 3 (`main.tex:168-171`) | `lemma3_twoRank_LField` | [Defs.lean](Papers/arxiv_2001_00865/Defs.lean) |
| Remark 1 (`main.tex:205-207`) | `remark1_mem_normUnitsSubgroup_iff` | [Decomposition.lean](Papers/arxiv_2001_00865/Decomposition.lean) |
| Lemma 4 (`main.tex:244-247`) | `lemma4_isRamified_LField_iff`, `ramifiedPlaceCount_LField_eq_sum` | [Decomposition.lean](Papers/arxiv_2001_00865/Decomposition.lean) |
| Proposition 1 (`main.tex:249-251`) | `prop1_primesOver_eq_four_iff` | [Decomposition.lean](Papers/arxiv_2001_00865/Decomposition.lean) |
| Remark 2 (`main.tex:292-297`) | `remark2_primesOver_K3_K4_of_mod16_nine`, `remark2_primesOver_K3_K4_of_mod16_seven` | [Decomposition.lean](Papers/arxiv_2001_00865/Decomposition.lean) |
| Proposition 2 (`main.tex:303-305`) | `prop2_primesOver_eq_two_iff` | [Decomposition.lean](Papers/arxiv_2001_00865/Decomposition.lean) |
| Lemma 5 (`main.tex:309-325`) | `lemma5_hilbertSym_mod8` | [Symbols.lean](Papers/arxiv_2001_00865/Symbols.lean) |
| Lemma 6 (`main.tex:329-335`) | `lemma6_hilbertSym_mod16_nine` | [Symbols.lean](Papers/arxiv_2001_00865/Symbols.lean) |
| Theorem 1 (`main.tex:383-398`) | `thm_main` | [MainResults.lean](Papers/arxiv_2001_00865/MainResults.lean) |
| Theorem 2 (`main.tex:465-468`) | `thm_3` | [MainResults.lean](Papers/arxiv_2001_00865/MainResults.lean) |
| Lemma 7 (`main.tex:485-516`, repaired) | `lemma7_hilbertSym_mod16_seven_repaired`, `lemma7_k9_counterexample` | [Appendix.lean](Papers/arxiv_2001_00865/Appendix.lean) |
| Theorem 3 (Appendix Theorem, `main.tex:552-556`) | `thm_appendix` | [Appendix.lean](Papers/arxiv_2001_00865/Appendix.lean) |

## Supporting Shared Modules

The formalization uses `Mathlib`, `TauCeti`, and reusable paper-independent modules in `PaperLib/`:

- `PaperLib.NumberTheory.ClassFieldTheory.QuadraticAmbiguousIdeals` and `AmbiguousClassFormula`: ambiguous ideal classes and Gras's formula for quadratic extensions over base fields of odd class number.
- `PaperLib.NumberTheory.TwoPowerCyclotomic.SmallClassNumber`: odd class numbers of $\mathbb{Q}(\zeta_{2^n})$ and circular unit generation for $n \le 5$.
- `PaperLib.NumberTheory.Iwasawa.TwoHilbertField`, `RankStabilization`, `CyclotomicTwoRank`, and `PaperLib.Algebra.Group.TwoPowerAction`: 2-Hilbert class field action, Fukuda's rank stabilization theorem for $\mathbb{Z}_2$-extensions, and application to the cyclotomic $\mathbb{Z}_2$-tower over $\mathbb{Q}(\sqrt{d}, \sqrt{-1})$.

## Formalization Notes

This note documents a statement discrepancy identified during the Lean 4 formalization of Mohamed Mahmoud Chems-Eddin, *"The rank of the 2-class group of some fields with large degree"* (`arXiv:2001.00865v1`, *Algebra Colloquium* 29(2):181–188, 2022).

### 1. Lemma 7 (`main.tex:501`): Value for $k \equiv 9 \pmod{16}$

### Claim in Source (`arXiv:2001.00865v1`, `main.tex:485-516`)

For an integer $n \ge 4$, a rational prime $p \equiv 7 \pmod{16}$, and a prime ideal $\mathfrak{p}_{K_n}$ of $K_n = \mathbb{Q}(\zeta_{2^n})$ dividing $p$, Lemma 7 lists the quadratic Hilbert norm residue symbols $\left(\frac{\xi_{k,n}, p}{\mathfrak{p}_{K_n}}\right)$ in terms of the residue class of $k \pmod{16}$. In particular, `main.tex:501` states:

$$\left(\frac{\xi_{k,n}, p}{\mathfrak{p}_{K_n}}\right) = 1 \quad \text{if } k \equiv 9 \pmod{16}.$$

### Mathematical Analysis

This sign value does not hold: for every $n \ge 4$, every prime $p \equiv 7 \pmod{16}$, every prime ideal $\mathfrak{p}_{K_n}$ of $K_n$ dividing $p$, and every $k \equiv 9 \pmod{16}$, the true value is $-1$ rather than $1$.

1. By Remark 2 and Proposition 1, every prime of $K_4$ dividing $p \equiv 7 \pmod{16}$ stays inert in $K_n / K_4$ and has residue degree $2$ over $\mathbb{F}_p$. Using norm transfer across inert primes (`hilbertSym_xiUnit_eq_of_inert`) and $16$-periodicity of $\xi_{k,4}$ up to $\pm 1$ (`hilbertSym_xiUnit_mod_twoPow`), where $(-1, p / \mathfrak{p}_{K_4}) = 1$, we obtain
   $$\left(\frac{\xi_{k,n}, p}{\mathfrak{p}_{K_n}}\right) = \left(\frac{\xi_{9,4}, p}{\mathfrak{p}_{K_4}}\right)$$
   for all $k \equiv 9 \pmod{16}$.
2. Since $9 \equiv -7 \pmod{16}$ and $\xi_{-a, 4} = \xi_{a, 4}$ in $K_4^+$, we have $\xi_{9,4} = \xi_{7,4}$ identically in $\mathcal{O}_{K_4}^\times$ (`xiUnit_four_symm`).
3. Using the defining identity $\xi_{7,4}(1 - \zeta_{16}) = \zeta_{16}^{-3}(1 - \zeta_{16}^7)$ and $\zeta_{16}^7 = -\zeta_{16}^{-1}$, one finds
   $$\xi_{7,4}(1 - \zeta_{16})^2 = (\zeta_{16}^{-2})^2 (1 - \zeta_{16}^2).$$
   Modulo $\mathfrak{p}_{K_4}$, Frobenius acts on $\zeta_{16}$ by $w \mapsto w^p = -w^{-1}$ (as $p \equiv 7 \pmod{16}$), so the relative norm from $\mathbb{F}_{p^2}$ to $\mathbb{F}_p$ of $1 - w^2$ is $(1 - w^2)(1 - w^{-2}) = 2 - (w^2 + w^{-2})$. Moreover, $(w + w^{-1})^2 = 2 + (w^2 + w^{-2})$ satisfies $(w + w^{-1})^p = -(w + w^{-1})$, so $2 + (w^2 + w^{-2})$ is a non-square in $\mathbb{F}_p$. Because $(2 + (w^2 + w^{-2}))(2 - (w^2 + w^{-2})) = 2$ and $\left(\frac{2}{p}\right) = 1$ for $p \equiv 7 \pmod{16}$, it follows that $2 - (w^2 + w^{-2})$ is a non-square in $\mathbb{F}_p$, and hence
   $$\left(\frac{\xi_{9,4}, p}{\mathfrak{p}_{K_4}}\right) = \left(\frac{\xi_{7,4}, p}{\mathfrak{p}_{K_4}}\right) = \left(\frac{1 - \zeta_{16}^2, p}{\mathfrak{p}_{K_4}}\right) = -1.$$

For the same reason, the three signs $\varepsilon_1, \varepsilon_2, \varepsilon_3 \in \{-1, 1\}$ in Lemma 7 are all unconditionally equal to $-1$, and the level-$4$ symbols satisfy $\left(\frac{\xi_{7,4}, p}{\mathfrak{p}_{K_4}}\right) = -1$ and $\left(\frac{\xi_{3,4}, p}{\mathfrak{p}_{K_4}}\right)\left(\frac{\xi_{5,4}, p}{\mathfrak{p}_{K_4}}\right) = -1$.

### Compiling Counterexample and Sharp Repair

- **Counterexample**: `Papers.arxiv_2001_00865.lemma7_k9_counterexample` in [Appendix.lean](Papers/arxiv_2001_00865/Appendix.lean) exhibits an explicit prime ideal $v$ of $\mathcal{O}_{K_5}$ lying over $(7)$ for $n = 5$, $p = 7$, $k = 9$ (all hypotheses of Lemma 7 hold) satisfying
  $$\left(\frac{\xi_{9,5}, 7}{v}\right) = -1 \neq 1.$$
- **Repaired Lemma**: `Papers.arxiv_2001_00865.lemma7_hilbertSym_mod16_seven_repaired` in [Appendix.lean](Papers/arxiv_2001_00865/Appendix.lean) states and proves the corrected values for all odd $k$ alongside $\varepsilon_1 = \varepsilon_2 = \varepsilon_3 = -1$, $\left(\frac{\xi_{7,4}, p}{v_4}\right) = -1$, and $\left(\frac{\xi_{3,4}, p}{v_4}\right)\left(\frac{\xi_{5,4}, p}{v_4}\right) = -1$.

### Impact on Subsequent Results

Theorem 3 (Appendix Theorem, `Papers.arxiv_2001_00865.thm_appendix`, `main.tex:552-556`) remains valid. In its proof, comparing levels $n = 4$ and $n = 5$ uses the image of the norm-symbol homomorphism $\Phi_n : \mathcal{O}_{K_n}^\times \to (S_4 \to \{\pm 1\})$; because $\left(\frac{\xi_{9,5}, p}{v_5}\right) = -1 = \left(\frac{\xi_{7,4}, p}{v_4}\right)$ at primes $p \equiv 7 \pmod{16}$ (and matches $\xi_{7,4}$ at primes $\equiv \pm 3 \pmod 8$ and $\equiv 9 \pmod{16}$ as well), $\Phi_5(\xi_{9,5}) = \Phi_4(\xi_{7,4})$, so the unit-norm subgroup index is still unchanged between $K_4$ and $K_5$.
