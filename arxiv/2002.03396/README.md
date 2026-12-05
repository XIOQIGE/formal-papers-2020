# On Some Solutions to Hofstadter's $V$-Recurrence

Lean 4 formalization of *On Some Solutions to Hofstadter's $V$-Recurrence* by Altug Alkan, Nathan Fox, Orhan Ozgur Aybar, and Zehra Akdeniz (`arXiv:2002.03396v1` / `arXiv:2002.03396v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Altug Alkan, Nathan Fox, Orhan Ozgur Aybar, and Zehra Akdeniz, *"On Some Solutions to Hofstadter's $V$-Recurrence"*, `arXiv:2002.03396v1` (`arXiv:2002.03396v1`, `AANFOOAZA_Vpaper.tex`). Each item cites the compiled `.tex` location, provides a Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions, and points to the amended statement proved in `Papers/arxiv_2002_03396/`.

---

### 1. Theorem 1 (, `AANFOOAZA_Vpaper.tex` lines 652–705)

#### Source location and statement
In Section 3.2, Theorem 1 (, lines 652–705) states that for integers $K, b_0, b_1, b_2, b_4, a_f, a_g, m$ satisfying the given congruence and range conditions, any initial condition satisfying Restrictions 1–7 produces a solution $V_G$ to the $V$-recurrence of the form $V_G(K + 5k) = 5f(k) + b_0$, $V_G(K + 5k + 1) = 5g(k) + b_1$, $V_G(K + 5k + 2) = 5k + b_2$, $V_G(K + 5k + 3) = 5m$, $V_G(K + 5k + 4) = 5k + b_4$ for $k \ge 0$, where Restriction 5 specifies only $V_G(K - 2) = 5m$ and Restriction 7 feeds $n_0 = \lfloor (K - 1) / 5 \rfloor$ initial values into $(f, g)$ and requires $f(n) \le n + \frac{b_0 - 1}{5}$, $g(n - 1) \le n + \frac{b_1 + 1}{5}$, and $g(n) \le n + \frac{b_1 + 1}{5}$ for all $n > n_0$.

#### Note
Three minor alignment and boundary issues arise in the stated hypotheses and conclusion:
1. **1-based Golomb index alignment**: In Section 3.1 and Restriction 7 (as well as Propositions 4 and 5, lines 869 and 910), the Golomb-like sequences $(f, g)$ are 1-indexed, with the $n_0$ extracted initial values occupying indices $1, \dots, n_0$ and the recurrence starting at $n = n_0 + 1$. Consequently, for $k \ge 0$, index $K + 5k$ corresponds to $f(k + n_0 + 1)$ and index $K + 5k + 1$ corresponds to $g(k + n_0 + 1)$ rather than $f(k)$ and $g(k)$ (for example, in Proposition 4 with $K = 10$ and $n_0 = 1$, $V_G(10) = 6 = 5f(2) + 1 \ne 5f(1) + 1$).
2. **Earlier residue-$K + 3$ initial terms when $n_0 \ge 2$**: In the $n - K \equiv 2 \pmod{5}$ and $n - K \equiv 4 \pmod{5}$ cases, the parent spots $K + 5(n - g(n) - \frac{b_1 + 1}{5} - n_0 - 1) + 3$ and $K + 5(n - f(n) - \frac{b_0 - 1}{5} - n_0 - 1) + 3$ can land on indices $K + 3 - 5i$ with $2 \le i \le r_3$ when $n_0 \ge 2$, which are not constrained by $V_G(K - 2) = 5m$ alone. In particular, under Proposition 5's exact parameters $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (22, 1, -1, 17, 23, 2, 8, 2)$ ($n_0 = 4$, where $(b_0 - 1) / 5 = (b_1 + 1) / 5 = 0$), modifying the unconstrained $10$th entry of Proposition 5's 21-term prefix from $10$ to $15$ leaves all parameter conditions, Restrictions 1–6 (including $V_G(20) = 10$), and the extracted slow Golomb-like pair $(f, g)$ of Proposition 2 unchanged (satisfying $f(n) \le n$, $g(n - 1) \le n$, and $g(n) \le n$ for all $n > 4$), yet yields $V_G(24) = 22 \ne 17 = 5 \cdot 0 + b_2$.
3. **Sign of the Golomb shift offsets in Restriction 7**: Because the Golomb-like system subtracts $c_f = \frac{b_1 + 1}{5}$ and $c_g = \frac{b_0 - 1}{5}$ inside its nested arguments (and parent steps must be positive so lookups remain in $\{1, \dots, n - 1\}$), the upper bounds in Restriction 7 must subtract rather than add $\frac{b_0 - 1}{5}$ and $\frac{b_1 + 1}{5}$ (the two signs coincide when $b_0 = 1$ and $b_1 = -1$, as in Propositions 4 and 5). For $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (10, 6, 4, 12, 13, 2, 3, 1)$, $g(1) = 1 \le 2 + \frac{4 + 1}{5} = 3$ satisfies the printed upper bound at $n = 2$, while $2 - g(1) - \frac{4 + 1}{5} = 0 < 1$ causes $f(2)$ to refer to non-positive index $0$.

#### Lean counterexamples and amended theorem
- Counterexamples: `Papers.arxiv_2002_03396.counterexample_thm_infv_full` (`Papers/arxiv_2002_03396/ConcreteSolutions.lean`) and `Papers.arxiv_2002_03396.counterexample_thm_infv_sign_offset` (`Papers/arxiv_2002_03396/VFamily.lean`).
- Amended statements: `Papers.arxiv_2002_03396.thm_infv` and its $r_3 = 1$ specialization `Papers.arxiv_2002_03396.thm_infv_single` (`Papers/arxiv_2002_03396/VFamily.lean`), which directly entail Propositions 4 and 5 (`prop_v1`, `prop_v2`).

---

### 2. Theorem 2 (, `AANFOOAZA_Vpaper.tex` lines 940–993)

#### Source location and statement
In Section 3.3, Theorem 2 (, lines 940–993) states the companion period-$5$ solution family $H_G(K + 5k) = 5k + b_0$, $H_G(K + 5k + 1) = 5k + b_1$, $H_G(K + 5k + 2) = 5f(k) + b_2$, $H_G(K + 5k + 3) = 5m$, $H_G(K + 5k + 4) = 5g(k) + b_4$ for the $H$-recurrence. Restriction 6 specifies $H_G(K - 2) = 5m$, and Restriction 7 (lines 985 and 989) writes the extracted initial conditions as $\frac{H_G(K - 5(n_0 - j) + 2) - b_0}{5}$ and $\frac{H_G(K - 5(n_0 - j) + 4) - b_1}{5}$ with $n_0 = \lfloor (K + 1) / 5 \rfloor$ and bounds $f(n - 1) \le n + \frac{b_2 + 3}{5}$, $f(n) \le n + \frac{b_2 - 2}{5}$, and $g(n - 1) \le n + \frac{b_4 + 2}{5}$ for $n > n_0$. (Line 977 also contains a minor typographical $V_G(K + 3 - b_1)$ for $H_G(K + 3 - b_1)$, and line 985 writes $5(n_0 - 2 + 2)$ for $5(n_0 - 2) + 2$.)

#### Note
1. **Subtracted constants in Restriction 7**: Because the Golomb-interleaved subsequences sit at residues $K + 2$ (with offset $b_2$) and $K + 4$ (with offset $b_4$), the numerators in Restriction 7 must subtract $b_2$ and $b_4$ rather than $b_0$ and $b_1$ (matching how Propositions 6 and 7 apply Theorem 2 in lines 1103 and 1144). On Proposition 6's parameters $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (12, 11, 14, 2, -2, 4, 1, 1)$ and 11-term prefix, subtracting $b_0 = 11$ and $b_1 = 14$ produces non-integer initial lists $\langle -9/5, -4/5 \rangle$ and $\langle -11/5, -11/5 \rangle$, causing the Golomb-like recurrence to terminate at $n = 3$.
2. **Index alignment, earlier residue-$K + 3$ initial terms, and offset signs**: Parallel to Theorem 1, 1-indexed $(f, g)$ evaluate at $k + n_0 + 1$ for $k \ge 0$; Restriction 7's shift offsets subtract rather than add $\frac{b_2 - 2}{5}$ and $\frac{b_4 + 2}{5}$; and when $n_0 \ge 2$, the $n - K \equiv 0, 1 \pmod{5}$ cases can query earlier residue-$K + 3$ terms $H_G(K + 3 - 5i) = 5m$ ($2 \le i \le r_3$). Even after replacing $b_0, b_1$ with $b_2, b_4$ in Restriction 7, on Proposition 6's parameters $(12, 11, 14, 2, -2, 4, 1, 1)$ ($n_0 = 2$, where $(b_2 - 2) / 5 = (b_4 + 2) / 5 = 0$), changing the unconstrained $5$th term of the 11-term prefix from $5$ to $10$ preserves all parameter assumptions, Restrictions 1–6 (including $H_G(10) = 5$), and Proposition 1's slow Golomb-like pair $(f, g)$ (satisfying $f(n - 1) \le n + 1$, $f(n) \le n$, and $g(n - 1) \le n$ for all $n > 2$), while yielding $H_G(12) = 16 \ne 11$ and termination at $H_G(14)$.

#### Lean counterexamples and amended theorem
- Counterexamples: `Papers.arxiv_2002_03396.counterexample_thm_infh_numerator_offsets` (`Papers/arxiv_2002_03396/HFamily.lean`) and `Papers.arxiv_2002_03396.counterexample_thm_infh_full` (`Papers/arxiv_2002_03396/ConcreteSolutions.lean`).
- Amended statements: `Papers.arxiv_2002_03396.thm_infh` and its $r_3 = 1$ specialization `Papers.arxiv_2002_03396.thm_infh_single` (`Papers/arxiv_2002_03396/HFamily.lean`), which directly entail Propositions 6 and 7 (`prop_h1`, `prop_h2`, and `thm_infh_single_hSol1`).

---

### 3. Proposition 7 (, `AANFOOAZA_Vpaper.tex` lines 1118–1130)

#### Source location and statement
In Section 3.4, Proposition 7 (, lines 1118–1130) states that the initial conditions $\langle 4, 2, 5, 3, 1, 4, 7, 5 \rangle$ to the $H$-recurrence generate a solution satisfying, for $k \ge 3$,
$$H_G(5k) = 5k - 9, \quad H_G(5k + 1) = 5k - 6, \quad H_G(5k + 2) = 5f(k) + 2, \quad H_G(5k + 3) = 10, \quad H_G(5k + 4) = 5g(k) - 2,$$
where $f$ and $g$ are the 1-indexed sequences of Proposition 3.

#### Note
In the proof of Proposition 7 (line 1144), $K = 25$ and $n_0 = 5$, so the five initial values at $H_G(2), H_G(7), H_G(12), H_G(17), H_G(22)$ correspond to $f(1), f(2), f(3), f(4), f(5)$, and $H_G(4), H_G(9), H_G(14), H_G(19), H_G(24)$ correspond to $g(1), g(2), g(3), g(4), g(5)$. Index $5k + 2$ therefore corresponds to $f(k + 1)$ and index $5k + 4$ to $g(k + 1)$ rather than $f(k)$ and $g(k)$. At $k = 3$, the generated sequence satisfies $H_G(17) = 12$ and $H_G(19) = 13$ (as listed on line 1134), whereas Proposition 3 gives $f(3) = 1$ and $g(3) = 2$, so $5f(3) + 2 = 7 \ne 12$ and $5g(3) - 2 = 8 \ne 13$.

#### Lean counterexample and amended proposition
- Counterexample: `Papers.arxiv_2002_03396.counterexample_prop_h2_unshifted` (`Papers/arxiv_2002_03396/ConcreteSolutions.lean`).
- Amended statement: `Papers.arxiv_2002_03396.prop_h2` (`Papers/arxiv_2002_03396/ConcreteSolutions.lean`), proving $H_G(5k + 2) = 5f(k + 1) + 2$ and $H_G(5k + 4) = 5g(k + 1) - 2$ (along with $H_G(5k) = 5k - 9$, $H_G(5k + 1) = 5k - 6$, and $H_G(5k + 3) = 10$) for all $k \ge 3$.

## Source & Attribution

- **Title**: *On Some Solutions to Hofstadter's $V$-Recurrence*
- **Author(s)**: Altug Alkan, Nathan Fox, Orhan Ozgur Aybar, Zehra Akdeniz
- **Copyright**: Copyright © 2020 Altug Alkan, Nathan Fox, Orhan Ozgur Aybar, Zehra Akdeniz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.03396 (`arXiv:2002.03396v1` / `arXiv:2002.03396v1`, 2020-02-09); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, and theorems sit in `namespace Papers.arxiv_2002_03396` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero imported megatheorems:

- **Formalized in full (Sections 1, 2.1, 2.2 definitions, and all of Section 3)**:
  - The two-parameter Hofstadter-Huber nested recurrence $Q_{r,s}(n) = Q_{r,s}(n - Q_{r,s}(n - r)) + Q_{r,s}(n - Q_{r,s}(n - s))$ and its specializations $Q = Q_{1,2}$, $V = Q_{1,4}$, and $H = Q_{2,3}$, together with liveness, mortality ("dies") and mortality persistence for $r = 1$, slow sequences, shift invariance, mother and father spots, and spot-based generational partitions.
  - Definitions 1–3 ($W(n)$, $P_s(n)$, $P(n)$, $R(n)$) and Equation (2.1) ($S_c(n)$, $M_k(S_c)$, $\alpha(k, S_c)$) for the chaotic sequence $V_c$ with initial condition $\langle 3, 4, 5, 4, 5, 6 \rangle$, order-free generational averages, Cauchy-Schwarz nonnegativity of the generational variance, and verified initial entries from Tables 1 and 2 ($P(1..4)$, $R(1..3)$, and $M_3(S_c) = 3 / 4$ in `genM_three`).
  - Definition 4 (coupled Golomb-like systems), Conjecture 1 formalized as the open-conjecture predicate `GolombLikeAsymptoticConjecture` (not assumed by any theorem), Propositions 1–3 (`prop_fg1`, `prop_fg2`, `prop_fg12`) proving slowness and exact finite level-set multiplicities for all three Golomb-like systems, and unconditional verification that all three slow systems satisfy the $\sqrt{(d_f + d_g)n}$ asymptotic law of Conjecture 1.
  - All eight representative period-$5$ constant/linear interleaved solutions in Tables 4 and 5, the general period-$5$ Golomb-interleaved solution families of Theorems 1 and 2 (`thm_infv`, `thm_infv_single`, `thm_infh`, `thm_infh_single`), and the concrete solutions of Propositions 4–7 (`prop_v1`, `prop_v2`, `prop_h1`, `prop_h2`) proved directly as specializations of Theorems 1 and 2.
- **Empirical computational tabulations outside formal theorem scope (Section 2)**:
  - Section 2 reports large-scale numerical experiments on $V_c$, including Tables 1–3 up to generation $k = 20$ ($P(20) = 2{,}794{,}765$, $R(20) = 4{,}650{,}379$) and termination of $V_c$ at $n = 3{,}080{,}193{,}026$. Those multi-million-term and multi-billion-term empirical computations are not stated as theorems in the preprint and are outside the scope of kernel evaluation; the exact definitions, initial generation boundaries, and generation-$3$ deviation `genM_three` are formalized in `GenerationalStructure.lean`.
- **Statement adjustments (`## Formalization Notes`)**:
  - Minor index-alignment, sign-offset, and residue-$K + 3$ initial-term adjustments in Theorem 1, Theorem 2, and Proposition 7 (such as $H_G(5k + 2) = 5f(k + 1) + 2$ and $H_G(5k + 4) = 5g(k + 1) - 2$ in Proposition 7) are documented with Lean counterexamples in `## Formalization Notes`.

## Module Mapping

| Paper Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Sections 1 & 3.1 (Def. 4, Conj. 1, shift invariance) | `Papers/arxiv_2002_03396/Defs.lean` | `generateQrs`, `generateV`, `generateH`, `IsInfiniteSeq`, `SeqDies`, `IsSlowSeq`, `isTotalQrsSolutionFrom_shift`, `golombFG`, `golombIntFG`, `GolombLikeAsymptoticConjecture` |
| Sections 2.1 & 2.2 (Defs 1–3, Eq. (2.1), Tables 1–2) | `Papers/arxiv_2002_03396/GenerationalStructure.lean` | `motherSpot`, `fatherSpot`, `HasGenerationalStructure`, `vcSeq`, `genW`, `genPs`, `genP`, `genR`, `noiseSc`, `genAvg`, `genM`, `genM_three`, `genAlpha` |
| Section 3.1.1 (Propositions 1, 2, 3) | `Papers/arxiv_2002_03396/GolombSystems.lean` | `golombF1`/`golombG1`, `golombF2`/`golombG2`, `golombF3`/`golombG3`, `prop_fg1`, `prop_fg2`, `prop_fg12`, `hasGolombAsymptoticGrowth_fg1`, `hasGolombAsymptoticGrowth_fg2`, `hasGolombAsymptoticGrowth_fg12` |
| Section 3 (Table 4) & Section 3.2 (Theorem 1) | `Papers/arxiv_2002_03396/VFamily.lean` | `tabIcv1_closedForm`–`tabIcv4_closedForm`, `vFamilyFIc`, `vFamilyGIc`, `thm_infv`, `thm_infv_single`, `counterexample_thm_infv_sign_offset` |
| Section 3.3 (Table 5 & Theorem 2) | `Papers/arxiv_2002_03396/HFamily.lean` | `tabIch1_closedForm`–`tabIch4_closedForm`, `hFamilyFIc`, `hFamilyGIc`, `thm_infh`, `thm_infh_single`, `counterexample_thm_infh_numerator_offsets` |
| Section 3.2.1 (Propositions 4–5) & Section 3.4 (Propositions 6–7) | `Papers/arxiv_2002_03396/ConcreteSolutions.lean` | `prop_v1`, `prop_v2`, `prop_h1`, `thm_infh_single_hSol1`, `prop_h2`, `counterexample_prop_h2_unshifted`, `counterexample_thm_infv_full`, `counterexample_thm_infh_full` |
| Paper Umbrella | `Papers/arxiv_2002_03396.lean` | Re-exports all modules of the formalization |
