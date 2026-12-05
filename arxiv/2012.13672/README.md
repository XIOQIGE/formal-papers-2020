# An Extension of a Supercongruence of Long and Ramakrishna (`arXiv:2012.13672v1`)

Lean 4 formalization of Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a
supercongruence of Long and Ramakrishna* (`arXiv:2012.13672v1`, version `arXiv:2012.13672v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Formalization Notes

Reference source: Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a
supercongruence of Long and Ramakrishna* (`arXiv:2012.13672v1`, version `arXiv:2012.13672v1`, staged
LaTeX source `main.tex`, published in *Proc. Amer. Math. Soc.*, DOI
`10.1090/proc/16179`).

All main theorems, corollaries, and final congruences in the paper hold as stated. One intermediate
algebraic step in the proof of Theorem 1 requires a minor adjustment:

### 1. Intermediate prefactor denominator identity in Section 2 (`main.tex`, lines 314–321)

- **Source location**: `main.tex`, Section 2,
  lines 314–321 (`arXiv:2012.13672v1`).
- **Note**: In the proof that the Whipple prefactor is divisible by $p^2$, the intermediate
  display writes
  $$\frac{\left(1 + \frac{r}{5}\right)_{n}\left(1 - \frac{r}{5}\right)_{n}}
         {\left(1 - \frac{3ip}{5}\right)_{n}\left(1 + \frac{3ip}{5}\right)_{n}}
    = \frac{\left(1 + \frac{r}{5}\right)_{n}\left(1 - \frac{r}{5}\right)_{n}}
           {\left(1 + \frac{9p^2}{25}\right)_{n}},
    \qquad n = \frac{3p - r}{5}.$$
  For $n \ge 2$, the product of rising Pochhammer symbols in the denominator is
  $$\left(1 - \frac{3ip}{5}\right)_n \left(1 + \frac{3ip}{5}\right)_n
    = \prod_{j=1}^{n} \left(j^2 + \frac{9p^2}{25}\right),$$
  which does not equal $\left(1 + \frac{9p^2}{25}\right)_n = \prod_{j=1}^{n}\left(j + \frac{9p^2}{25}\right)$
  (for instance, modulo $p^2$ the former is congruent to $(n!)^2$ whereas the latter is congruent
  to $n!$).
- **Lean counterexample**:
  `Papers.arxiv_2012_13672.whipple_six_five_prefactor_intermediate_eq_counterexample` in
  `Papers/arxiv_2012_13672/Theorem1.lean` proves that at the admissible Theorem 1 parameters
  $r = 1$, $p = 7$ ($n = 4$; admissibility is independently witnessed by
  `Papers.arxiv_2012_13672.theorem1_supercongruence_witness_seven`), the two prefactor quotients
  are unequal in $\mathbb{Q}(i)$.
- **Amended proof step**: The conclusion of the display — that the Whipple prefactor is divisible
  by $p^2$ in $\mathbb{Z}_{(p)}[i]$ — remains completely valid. Since $n < p$, both
  $(1 - 3ip/5)_n (1 + 3ip/5)_n \equiv (n!)^2 \pmod{p^2}$ (via
  `NumberTheory.ascPochhammer_mul_imag_mod`) and $(n!)^2$ are units in $\mathbb{Z}_{(p)}[i]$, while
  each numerator factor $(1 + r/5)_n$ and $(1 - r/5)_n$ contributes a factor of $p$. This is
  formalized in `Papers.arxiv_2012_13672.whipple_six_five_prefactor_dvd_sq`.

## Source & Attribution

- **Title**: *An extension of a supercongruence of Long and Ramakrishna*
- **Author(s)**: Victor J. W. Guo, Ji-Cai Liu, Michael J. Schlosser
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2012.13672 (`arXiv:2012.13672v1`, version `arXiv:2012.13672v1`);
  staged LaTeX source in `main.tex`;
  DOI: https://doi.org/10.1090/proc/16179; Proceedings of the American Mathematical Society
  (2022-12-15)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0
  1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled results of `main.tex`
(Sections 1–4, stopping at `\end{document}`):

1. **Main Theorem 1**: for every odd integer $r \le 1$ coprime to $5$ and every
   prime $p$ with $p \equiv -r/2 \pmod 5$ and $p \ge (5 - r)/2$,
   $$\sum_{k=0}^{p-1} (10k + r)\frac{(r/5)_k^5}{k!^5} \equiv 0 \pmod{p^4},$$
   proved unconditionally under standard Lean axioms via Whipple's well-poised ${}_7F_6(1)$
   transformation in $\mathbb{Q}(i)$, fourth-root-of-unity Pochhammer congruences in
   $\mathbb{Z}_{(p)}[i]$, and Karlsson–Minton's ${}_4F_3(1)$ summation.
2. **Main Theorem 2 and Section 1 specializations**: for every integer $r \le 1$
   coprime to $3$ and every prime $p$ with $p \equiv -r \pmod 3$ and $p \ge 3 - r$,
   $$\sum_{k=0}^{p-1} (6k + r)\frac{(r/3)_k^6}{k!^6} \equiv
     \frac{(-1)^{r+1}\,80 r p^4}{81} \cdot
     \frac{\Gamma_p\!\left(1 + \frac{r}{3}\right)^2}
          {\Gamma_p\!\left(1 + \frac{2r}{3}\right)^3 \Gamma_p\!\left(1 - \frac{r}{3}\right)^4}
     \sum_{k=0}^{1-r} \frac{(r-1)_k (r/3)_k^3}{(1)_k (2r/3)_k^3} \pmod{p^5},$$
   proved via Liu's ${}_7F_6(1) \to {}_4F_3(1)$ transformation in $\mathbb{Q}(\zeta_5)$, local
   fifth-cyclotomic congruences in $\mathbb{Z}_{(p)}[\zeta_5]$, and Morita's $p$-adic Gamma
   function, together with its $r = 1$ ($p \equiv 5 \pmod 6$, Long–Ramakrishna modulo $p^5$) and
   $r = -1$ ($p \equiv 1 \pmod 6$, Liu modulo $p^5$) specializations.
3. **Section 4 discussion, conjectures, and modulo-$p^2$ remark**:
   - The three open conjectures in Section 4 (`\eqref{eq:conj}`, Conjecture 1, Conjecture 2) are
     formalized faithfully as `Prop` definitions (not assumed as axioms).
   - Concrete verifications are proved for the conjectural $q$-analogue `\eqref{eq:conj}` at
     $(r, p) = (1, 2)$ and $(r, p) = (-1, 3)$, together with sanity checks for Conjecture 1 and a
     full proof of the Section 4 remark showing that Conjecture 2 holds modulo $p^2$.
4. **Source notes**: one intermediate equality in a Section 2 prefactor display (`main.tex`, lines
   314–321) does not hold for $n \ge 2$ and is documented with a Lean counterexample in
   `## Formalization Notes`; all theorems and final congruences in the paper hold as stated.

## Module Structure & Source Correspondence

| Paper section / items | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 prerequisites: Karlsson–Minton (`\eqref{eq:km}`), Whipple ${}_7F_6$ (`\eqref{eq:6f5-0}`), Liu ${}_7F_6 \to {}_4F_3$ (`\eqref{d-1}`) | `PaperLib.Analysis.SpecialFunctions.Hypergeometric.{KarlssonMinton,WellPoised,LiuTransformation}` | `Hypergeometric.terminatingGeneralized_karlssonMinton`, `Hypergeometric.terminatingGeneralized_whipple_seven_six`, `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu` |
| Section 1 prerequisites: Lemma 1 (`\eqref{bb-1}`–`\eqref{bb-4}`), Lemma 2 (`\eqref{bb-6}`) | `PaperLib.NumberTheory.Padics.MoritaPochhammer` | `PadicInt.liftRat`, `PadicInt.dvd_moritaGamma_sub`, `PadicInt.moritaGamma_mul_one_sub_of_dvd_sub`, `PadicInt.ascPochhammer_eval_mul_moritaGamma`, `PadicInt.ascPochhammer_eval_eq_neg_one_pow_mul_moritaGamma_div` |
| Section 2–3 cyclotomic Pochhammer congruences (`\eqref{eq:modp4}`, `\eqref{eq:modp2}`, fifth-root congruence) & $\mathbb{Z}_{(p)}$-descent | `PaperLib.NumberTheory.Supercongruence.{CyclotomicPochhammer,CyclotomicExtension}` | `NumberTheory.ascPochhammer_prod_fourth_roots_mod`, `NumberTheory.ascPochhammer_prod_fifth_roots_mod`, `NumberTheory.fifth_root_triple_prod`, `Rat.pLocalSubring`, `NumberTheory.monicAdjoin_pow_dvd_of_dvd` |
| Shared local arithmetic, `Rat.pLocalSubring`, `Rat.QModEq`, and Morita helpers | `Papers.arxiv_2012_13672.Arithmetic` | `Papers.arxiv_2012_13672.ascPochhammer_eval_eq_prod_range`, `Papers.arxiv_2012_13672.qModEq_div_of_isUnit`, `Papers.arxiv_2012_13672.norm_sub_le_of_qModEq`, `Papers.arxiv_2012_13672.dvd_moritaGamma_sub_of_div_three` |
| Section 2 setup & Whipple ${}_7F_6(1)$ specialization (`\eqref{eq:6f5}`) | `Papers.arxiv_2012_13672.Theorem1Setup` | `Papers.arxiv_2012_13672.theorem1Sum`, `Papers.arxiv_2012_13672.theorem1Sum_isModIntegral`, `Papers.arxiv_2012_13672.whipple_six_five_specialization` |
| Section 2 local congruences (`\eqref{eq:modp4}`, prefactor modulo $p^2$) | `Papers.arxiv_2012_13672.Theorem1Local` | `Papers.arxiv_2012_13672.whipple_six_five_lhs_mod_pow_four`, `Papers.arxiv_2012_13672.whipple_six_five_prefactor_dvd_sq` |
| Section 1–2: Theorem 1 (, `\eqref{eq:thm1}`), witnesses & formalization note counterexample | `Papers.arxiv_2012_13672.Theorem1` | `Papers.arxiv_2012_13672.whipple_six_five_four_three_dvd_sq`, `Papers.arxiv_2012_13672.theorem1_supercongruence`, `Papers.arxiv_2012_13672.theorem1_supercongruence_witness_seven`, `Papers.arxiv_2012_13672.theorem1_supercongruence_witness_neg_one_thirteen`, `Papers.arxiv_2012_13672.whipple_six_five_prefactor_intermediate_eq_counterexample` |
| Section 3 setup & Liu ${}_7F_6(1)$ specialization (`\eqref{d-1}`) | `Papers.arxiv_2012_13672.Theorem2Setup` | `Papers.arxiv_2012_13672.theorem2Sum`, `Papers.arxiv_2012_13672.theorem2RhsSum`, `Papers.arxiv_2012_13672.liu_seven_six_specialization` |
| Section 3 local fifth-cyclotomic LHS & ${}_4F_3(1)$ congruences (`\eqref{new-1}`, `\eqref{new-2}`) | `Papers.arxiv_2012_13672.Theorem2LHS` | `Papers.arxiv_2012_13672.liu_seven_six_lhs_mod_pow_five`, `Papers.arxiv_2012_13672.liu_seven_six_rhs_four_three_mod_p` |
| Section 3 prefactor congruence & rational Pochhammer supercongruence (`\eqref{new-3}`–`\eqref{new-7}`) | `Papers.arxiv_2012_13672.Theorem2Cyclotomic` | `Papers.arxiv_2012_13672.liu_seven_six_prefactor_mod_pow_five`, `Papers.arxiv_2012_13672.theorem2_pochhammer_supercongruence` |
| Section 3 Morita $p$-adic Gamma conversion (`\eqref{new-8}`) | `Papers.arxiv_2012_13672.Theorem2Gamma` | `Papers.arxiv_2012_13672.theorem2_pochhammer_ratio_mod_p`, `Papers.arxiv_2012_13672.moritaGamma_one_third_mul_two_third` |
| Section 1 & Section 3: Theorem 2, $r = \pm 1$ specializations & witnesses | `Papers.arxiv_2012_13672.Theorem2` | `Papers.arxiv_2012_13672.theorem2_supercongruence`, `Papers.arxiv_2012_13672.theorem2_cor_long_ramakrishna_mod_five`, `Papers.arxiv_2012_13672.theorem2_cor_liu_mod_five`, `Papers.arxiv_2012_13672.theorem2_supercongruence_witness_five`, `Papers.arxiv_2012_13672.theorem2_supercongruence_witness_seven`, `Papers.arxiv_2012_13672.theorem2_supercongruence_witness_neg_two_five` |
| Section 4: conjectural $q$-analogue (`\eqref{eq:conj}`) & concrete evaluations | `Papers.arxiv_2012_13672.DiscussionQAnalogue` | `Papers.arxiv_2012_13672.qCongruentZero`, `Papers.arxiv_2012_13672.ConjectureQAnalogue`, `Papers.arxiv_2012_13672.conjectureQAnalogue_one_two`, `Papers.arxiv_2012_13672.conjectureQAnalogue_neg_one_three` |
| Section 4: Conjecture 1 & Conjecture 2 (, `\eqref{conj-3}`) | `Papers.arxiv_2012_13672.DiscussionConjectures` | `Papers.arxiv_2012_13672.ConjectureOne`, `Papers.arxiv_2012_13672.conjectureOne_implies_mod_five`, `Papers.arxiv_2012_13672.ConjectureTwo` |
| Section 4: modulo-$p^2$ proof of Conjecture 2 & witnesses | `Papers.arxiv_2012_13672.Discussion` | `Papers.arxiv_2012_13672.conjectureTwo_mod_sq`, `Papers.arxiv_2012_13672.conjectureTwo_mod_sq_witness_one_seven`, `Papers.arxiv_2012_13672.conjectureTwo_mod_sq_witness_neg_one_eleven` |
| Umbrella re-export | `Papers.arxiv_2012_13672` | Re-exports all twelve paper modules above |
