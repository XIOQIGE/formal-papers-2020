# Formalization of `arXiv:2012.06676`: *A new approach to the Dyson rank conjectures*

This directory contains a complete, `sorry`-free Lean 4 formalization of Frank Garvan's paper *A new approach to the Dyson rank conjectures* (`arXiv:2012.06676v1`, published in *The Ramanujan Journal*, DOI: `10.1007/s11139-021-00530-8`).

All proofs—including the external literature theorems of Bradley–Thrush (2020, Theorem 7.5) and Hickerson–Mortenson (2014, Theorem 1.6), the four two-variable Hecke–Rogers rank identities, Dyson's mod $5$ rank conjecture, Ramanujan's Lost Notebook mod $5$ rank identity, and the mod $7$ linear system and product forms—are proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Summary of Formalized Results

Every compiled definition, lemma, theorem, corollary, and Remark identity in `main.tex` is formalized in `namespace Papers.arxiv_2012_06676` and re-exported by `Papers/arxiv_2012_06676.lean`:

### Section 1: Partitions, Rank Functions, and Dyson's Rank Conjectures (`main.tex:245–320`)
- **Definitions (`Defs.lean`):** `dysonRank` ($\text{largest part} - \text{number of parts}$), `rankCount` ($N(m, n)$), `rankCountMod` ($N(m, t, n)$), primitive roots `zeta5` and `zeta7`.
- **Dyson's mod $5$ rank conjecture (Dyson's Rank Conjectures 1.1, Eq. (1.4), `main.tex:279`):** Proved in `DysonMod5.lean` (`dyson_rank_conjecture_mod5`, `dyson_rank_conjecture_mod5_eq`), together with Ramanujan's congruence Eq. (1.1) (`ramanujan_congruence_mod5`, `main.tex:255`).
- **Dyson's mod $7$ rank conjecture (Dyson's Rank Conjectures 1.1, Eq. (1.5), `main.tex:281`):** Stated as `DysonRankConjectureMod7 : Prop` in `RamanujanMod5.lean`, together with its $7$-dissection equivalence `dysonMod7_iff_dissect_eq_zero` ($U_{7,5}(R(\zeta_7; X)) = 0$, `main.tex:1537–1540`). As noted in Section 5 of the paper (`main.tex:1611–1615`), Eq. (1.5) is not proved in this paper because only three linear equations are obtained for $R_1, R_3, R_4$.

### Section 2: Hecke–Rogers Series and Two-Variable Rank Identities (`main.tex:322–735`)
- **Generating function & theta series (`Defs.lean`, `RankGenFuncBasic.lean`, `RankLambert.lean`, `JbaPowerSeries.lean`):**
  - Two-variable rank generating function `rankGen` ($R(z; q)$) and formal series `rankGenSeries` ($R(z; X)$), Durfee-square product expansion and bilateral Lambert series Eq. (2.2) (`rankGenSeries_eq_tsum`, `rankGen_eq_lambert`, `main.tex:364–368`), and $z \leftrightarrow z^{-1}$ symmetry (`rankGen_inv`, `rankGenSeries_inv`).
  - Jacobi theta function `jTheta` ($j(z; q)$) and triple product Eq. (2.3) (`jTheta_eq_prod`, `jTheta_eq_tsum`, `main.tex:384–386`), $q$-product abbreviations `Jba` / `Jb` and formal power series counterparts `JbaPS` / `JbPS` (Eq. (2.4), `main.tex:390`).
  - Hickerson–Mortenson functions `heckeF` ($f_{a,b,c}$), `appellM` ($m(x, q, z)$), `heckeG` ($g_{a,b,c}$), and `hmG` ($g(x, q)$) (Eqs. (2.6)–(2.9), `main.tex:413–439`), together with `rankGen_eq_hmG` (Eq. (2.10), `main.tex:447`).
- **External literature theorems proved directly under standard Lean axioms:**
  - **Theorem 2.1 (Bradley–Thrush Theorem 7.5, Eq. (2.5), `main.tex:394–404`):** Proved in `BradleyThrush.lean` (`bradleyThrush_thm7_5`).
  - **Theorem 2.2 (Hickerson–Mortenson Theorem 1.6, `main.tex:458–464`):** Proved for all $n \ge 1$ with the repaired fourth argument $z_1 = y^n / x^n$ in `HickersonMortenson.lean` (`hickersonMortenson_thm1_6`), accompanied by the formal counterexample `hickersonMortenson_thm1_6_literal_counterexample` refuting the literal typo $y^n / x^2$ (see `## Formalization Notes` below).
- **Appell–Lerch identities (`AppellLerchBasic.lean`, `AppellLerchRank.lean`):**
  - Transformation laws Eqs. (2.12)–(2.15) (`appellM_mul_q`, `appellM_inv`, `appellM_q_mul`, `appellM_sub`, `main.tex:475–484`), three-term Weierstrass theta identity Eq. (2.16) (`weierstrass_three_term`, `main.tex:489–493`), Eq. (2.11) (`hmG_eq_appellM_combo`, `main.tex:452`), and Lemma 2.3 (Eq. (2.17), `lemma_jzqm`, `main.tex:499–508`).
- **Theorem 2.4 (`main.tex:554–588`) and Remark (`main.tex:589–598`):**
  - Identity Eq. (2.18) (`RankId1.lean`: `rankid1_analytic`, `rankid1_ps`).
  - Identity Eq. (2.19) (`RankIds24.lean`: `rankid2_analytic`, `rankid2_ps`) and its $z = 1$ corollary in the Remark (`RamanujanMod5.lean`: `eq_rankid2_one_remark`).
  - Identity Eq. (2.20) (`RankId3.lean`: `rankid3_analytic`, `rankid3_ps`, `eq_fHRid`, `eq_fgjzmid`).
  - Identity Eq. (2.21) (`RankId4.lean`: `rankid4_analytic`, `rankid4_ps`).

### Section 3: Proof of Dyson's Rank Conjecture Mod $5$ (`main.tex:736–1199`)
- **Atkin $U$-operators & $5$-dissections (`Defs.lean`, `ThetaDissections5.lean`, `JbaPowerSeries.lean`):**
  - Operators `PowerSeries.dissect` ($U_{p,r}$) and `Ustar` ($U^*_{p,m}$) with `dissect_Ustar` and `sum_Ustar_eq` (Eqs. (3.1)–(3.2), `main.tex:748–765`).
  - Lemma 3.1 (`eq_5diss1`, `eq_5diss2`, `eq_5diss3`, Eqs. (3.3)–(3.5), `main.tex:770–785`) and Lemma 3.2 (`eq_sift1`, `eq_sift2`, `eq_sift3`, Eqs. (3.6)–(3.8), `main.tex:799–812`).
  - Modular simplification identities Eq. (3.19) (`JbaPS_ten_one_mul_four`, `JbaPS_ten_two_mul_three`, `main.tex:1133–1138`).
- **Rank $5$-dissections & linear system (`RankId3.lean`, `RankIds24.lean`, `DysonMod5.lean`):**
  - Rogers's identity Eq. (3.9) (`RankId3.lean`: `eq_HRE12`, `main.tex:820–824`) and Eq. (3.10) (`RankIds24.lean`: `eq_T4EHRid`, `main.tex:878–884`).
  - Lemma 3.3 (`DysonMod5.lean`: `lemma_zR5dis`, `main.tex:829–837`) and Lemma 3.4 (`DysonMod5.lean`: `eq_U53R2id`, `eq_U54R2id`, Eqs. (3.11)–(3.12), `main.tex:886–903`).
  - Linear equations Eqs. (3.15)–(3.17) (`eq_EQ1`, `eq_EQ2`, `eq_EQ3`), elimination formula Eq. (3.18) (`eq_EQNSOL3`), vanishing $R_3(X) = 0$ (Eqs. (3.13)–(3.14): `eq_DRC5b`, `eq_DRC5a`), Dyson's mod $5$ rank conjecture (`dyson_rank_conjecture_mod5`), and product forms Eq. (3.20) (`eq_R2_q2_prodform`, `eq_R4_q2_prodform`) and Eq. (4.2) (`eq_R1_q_prodform`, `eq_R2_q_prodform`).

### Section 4: Proof of Ramanujan's Mod $5$ Rank Identity (`main.tex:1201–1479`)
- **Auxiliary series & Lemma 4.1 (`RamanujanMod5Parts.lean`):**
  - Definitions `RtwidPS` (Eq. (4.5), `main.tex:1268`), `ramanujanPhi5PS` ($\phi$), `ramanujanPsi5PS` ($\psi$), `ramanujanPsi5DivXPS` ($\psi(X)/X$), `RtwidQ15PS`, and `RtwidQ25PS`.
  - Product-shift identities `eq_Rtwidq15` (Eq. (4.15), `main.tex:1440–1446`) and `eq_Rtwidq25`, Hecke–Rogers expansions `eq_Rtwidq15id` (Eq. (4.9), `main.tex:1345–1349`) and `eq_Rtwidq25id`, and Lemma 4.1 (`eq_U50`, `eq_U54_mul_X`, `eq_U54`, Eqs. (4.6)–(4.7), `main.tex:1274–1286`).
- **Component formulas & Ramanujan's identity (`RamanujanMod5.lean`):**
  - Modular products `ramA5PS`, `ramB5PS`, `ramC5PS`, `ramD5PS` (`main.tex:1215–1218`), `eq_Rtwidzqdis` (Eq. (4.16), `main.tex:1460`), `eq_U50left` (Eq. (4.17), `main.tex:1470`), `eq_U54left`, component identities `eq_R05id` (Eq. (4.3), `main.tex:1253`) and `eq_R35id` (Eq. (4.4), `main.tex:1257`), and Ramanujan's Lost Notebook mod $5$ rank identity `eq_Ramid5` (Eq. (4.1), `main.tex:1205–1210`).

### Section 5: Equations for the Rank Mod $7$ (`main.tex:1480–1615`)
- **Theta $7$-dissections & sifts (`ThetaDissections7.lean`):**
  - Identity Eq. (5.1) (`eq_zth7dis_prim`, `eq_zth7dis`, `main.tex:1489–1492`) and mod-$7$ theta sifts (`dissect_seven_four_JbPS_sq`, `mod7_theta_eq73_identity`).
- **Lemma 5.1, linear equations Eqs. (5.2)–(5.4), and product forms (`Mod7.lean`):**
  - First two identities of Lemma 5.1 (`lemma_zR7dis1_part1`, `lemma_zR7dis1_part2`, `main.tex:1501–1510`), formal counterexample `lemma_zR7dis1_part3_literal_counterexample` refuting the missing factor $q$ in the printed third identity (`main.tex:1530`), and repaired third identity `lemma_zR7dis1_part3_repaired` (see `## Formalization Notes` below).
  - Linear system Eqs. (5.2)–(5.4) (`eq_EQN71`, `eq_EQN72`, `eq_EQN73`, `main.tex:1552–1585`) and product forms for $R_1, R_3, R_4$ (`eq_R1_mod7_prodform`, `eq_R3_mod7_prodform`, `eq_R4_mod7_prodform`, `main.tex:1607–1610`).

## Formalization Notes

Two minor typographical discrepancies in `main.tex` (`arXiv:2012.06676v1`) were identified and resolved with formal counterexamples and sharp repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponent in the fourth argument of $g_{n,n+1,n}$ in Theorem 2.2 (`main.tex:463`, `arXiv:2012.06676v1`):**
   - **Printed statement (`main.tex:460–464`):** For a positive integer $n$ and generic $x, y \in \mathbb{C}^*$,
     $$f_{n,n+1,n}(x,y,q) = g_{n,n+1,n}(x,y,q, y^n/x^2, x^n/y^n).$$
   - **Observation:** The fourth argument $z_1$ of $g_{n,n+1,n}$ is printed as $y^n / x^2$ instead of $y^n / x^n$ (which coincides with $y^n / x^2$ only when $n = 2$). For $n = 1$, Eq. (2.15) shows that replacing $y/x$ by $y/x^2$ adds a theta-quotient difference that is nonzero away from the locus $x = q^{3k}$ or $x^2 = q^{2-3k}$ ($k \in \mathbb{Z}$)—for instance, it vanishes at the generic point $x = -q$.
   - **Formal counterexample:** `Papers.arxiv_2012_06676.hickersonMortenson_thm1_6_literal_counterexample` (`Papers/arxiv_2012_06676/HickersonMortenson.lean`) exhibits explicit generic parameters $n = 1$, $x = 1/3$, $y = 1/5$, $q = 1/4$ satisfying all non-pole genericity conditions for which $f_{1,2,1}(x, y, q) \neq g_{1,2,1}(x, y, q, y/x^2, x/y)$.
   - **Sharp repair and downstream proof:** Replacing $z_1 = y^n / x^2$ by $z_1 = y^n / x^n$ matches Hickerson and Mortenson (2014, Theorem 1.6) as well as Garvan's own specialization Eq. (2.23) at `main.tex:667` ($g_{1,2,1}(z^{-1}q, z^{-2}q, q, z^{-1}, z)$). The repaired identity is proved for all $n \ge 1$ in `Papers.arxiv_2012_06676.hickersonMortenson_thm1_6` (`Papers/arxiv_2012_06676/HickersonMortenson.lean`) and used to complete the proof of Eq. (2.20) in `Papers.arxiv_2012_06676.rankid3_analytic` and `Papers.arxiv_2012_06676.rankid3_ps` (`Papers/arxiv_2012_06676/RankId3.lean`).

2. **Omitted factor $q$ in the third identity of Lemma 5.1 (`main.tex:1530`, `arXiv:2012.06676v1`):**
   - **Printed statement (`main.tex:1526–1530`):** For $\zeta = \exp(2\pi i / 7)$,
     $$U_{7,3}\Bigl((1+\zeta)(\zeta^2 q^2; q^2)_\infty (\zeta^{-2} q^2; q^2)_\infty (q^2; q^2)_\infty R(\zeta, q)\Bigr) = 2 \zeta^4 \frac{J_{14}^3}{J_7}.$$
   - **Observation:** A factor of $q$ is omitted on the right-hand side. Setting $q = 0$, the coefficient of $q^3$ in $(1+\zeta)(\zeta^2 q^2; q^2)_\infty (\zeta^{-2} q^2; q^2)_\infty (q^2; q^2)_\infty R(\zeta, q)$ vanishes, whereas $2 \zeta^4 J_{14}^3 / J_7$ has constant term $2 \zeta^4 \neq 0$.
   - **Formal counterexample:** `Papers.arxiv_2012_06676.lemma_zR7dis1_part3_literal_counterexample` (`Papers/arxiv_2012_06676/Mod7.lean`) proves that the constant coefficients of the two formal power series differ ($0 \neq 2\zeta_7^4$), refuting the unscaled right-hand side.
   - **Sharp repair and downstream proof:** Restoring the factor $q$ ($X$ in $\mathbb{C}\llbracket X \rrbracket$) gives
     $$U_{7,3}\Bigl((1+\zeta)(\zeta^2 q^2; q^2)_\infty (\zeta^{-2} q^2; q^2)_\infty (q^2; q^2)_\infty R(\zeta, q)\Bigr) = 2 \zeta^4 q \frac{J_{14}^3}{J_7},$$
     matching Eq. (5.4) at `main.tex:1584`. This repaired identity is proved in `Papers.arxiv_2012_06676.lemma_zR7dis1_part3_repaired` (`Papers/arxiv_2012_06676/Mod7.lean`) and used to derive `Papers.arxiv_2012_06676.eq_EQN73` and the mod-$7$ product forms for $R_1, R_3, R_4$.

## Source & Attribution

- **Title**: *A new approach to the Dyson rank conjectures*
- **Author(s)**: Frank Garvan
- **Copyright**: Copyright © 2020 Frank Garvan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06676 (`arXiv:2012.06676v1`); DOI: https://doi.org/10.1007/s11139-021-00530-8; *The Ramanujan Journal* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
