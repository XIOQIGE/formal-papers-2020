# Formalization of `arXiv:2006.12042v1`

Formalization in Lean 4 of Shelly Garion and Andrew W. Cross, *Synthesis of CNOT-Dihedral
circuits with optimal number of two qubit gates* (`arXiv:2006.12042v1`, Quantum 4, 369 (2020)).

## Formalization Notes

Four minor statement discrepancies observed in `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`) are recorded below and formally paired with counterexamples and
adjusted formulations in `Papers/arxiv_2006_12042/Errata.lean` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Corollary 5 (`lines 265–271`) bounds the exact-$r$ layer `fSet n m r`, not the cumulative set
   `fLeSet n m r` of operators with at most $r$ $CX$ gates (`2304 > 2048` at `n = 2, m = 8, r = 1`).
2. Remark 4 (, `lines 259–260`) requires $3 \le m / \gcd(m, 2)$ for
   $|H(1)| = 2|H(0)|$ at $n = 2$, failing for $m \in \{1, 2, 4\}$ (`|H(1)| = |H(0)| = 64` at `m = 4`).
3. Theorem 1 (, `lines 185, 442`) states an integer set equality that holds
   modulo $m / d$, and its proof writes $r < \lceil (m - d) / (2d) \rceil$ instead of $\le$
   (refuted by $CS^2$ at `m = 8` and $CS$ at `m = 3`).
4. Section 2 (`line 278`) omits the factor of $2$ in $T|u\rangle := e^{i\pi u/m}|u\rangle$
   (vs. $e^{2\pi i/m}$ at `line 120`).

---

### 1. Corollary 5: Single-Layer vs. Cumulative Count (`CNOT_Dihedral_CS_general_paper_final.tex:265-271`)

- **Compiled claim (`CNOT_Dihedral_CS_general_paper_final.tex:265-271`, `arXiv:2006.12042v1`)**:
  > *In order to generate all the elements in the $n$-qubit CNOT-Dihedral group $G=G(m)$ having at most $r$ $CX$ gates, the algorithm generates at most $(2m)^n \cdot (m/d)^r \cdot (n^2 - n)^r$ group elements.*
- **Note**: The expression $(2m)^n (m/d)^r (n^2 - n)^r$ bounds only the exact-$r$ layer $|F(r)|$ (`Papers.arxiv_2006_12042.card_fSet_le`), not the cumulative union $\bigcup_{k=0}^r F(k)$ (`fLeSet n m r`) of elements with *at most* $r$ $CX$ gates. Because $F(0)$ and $F(1)$ are disjoint (`disjoint_fSet_zero_one`), for $n = 2$, $r = 1$, and every $m \ge 1$ we have
  $$|\mathrm{fLeSet}(2, m, 1)| = (2m)^2 + \frac{8m^3}{d} > \frac{8m^3}{d} = (2m)^2 \cdot \frac{m}{d} \cdot (2^2 - 2)^1.$$
  At the benchmark $m = 8$ ($d = 2$), $|\mathrm{fLeSet}(2, 8, 1)| = 2304 > 2048$ (and the subset $\{U \in G(8) : \mathrm{minCXCountCS}(U) \le 1\}$ allowing $CS$/$CS^\dagger$ gates has cardinality $3072 > 2048$).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2006_12042.erratum_cor1_fLeSet_two_one_false` (counterexample to the bound at $n = 2, r = 1$ for all $0 < m$),
  - `Papers.arxiv_2006_12042.erratum_cor5_fLeSet_one_false` (counterexample at $n = 1, r \ge 1$ for all $0 < m$: $2m > 0$),
  - `Papers.arxiv_2006_12042.erratum_cor1_witness_m8` ($n = 2, m = 8, r = 1$: $2304 > 2048$),
  - `Papers.arxiv_2006_12042.erratum_cor1_minCXCountCS_m8` ($n = 2, m = 8, r = 1$ with $CS$/$CS^\dagger$ allowed: $3072 > 2048$).
- **Repairs**:
  - Single-layer bound: `Papers.arxiv_2006_12042.card_fSet_le`.
  - Cumulative sum bound: `Papers.arxiv_2006_12042.card_fLeSet_le`.
  - Closed-form geometric bound for $q = (m/d)(n^2 - n) \ge 2$: `Papers.arxiv_2006_12042.geom_card_fLeSet_le`.

---

### 2. Remark 4: Missing Cardinality Bars and $m \in \{1, 2, 4\}$ Cases (`CNOT_Dihedral_CS_general_paper_final.tex:256-263`)

- **Compiled claim (`CNOT_Dihedral_CS_general_paper_final.tex:259-262`, `arXiv:2006.12042v1`)**:
  > *Indeed, assume that $n=2$. If $H(r)$ is the subset of operators implementable by a circuit with $r$ $CS$ gates, then $H(1)=2 \cdot H(0)$ (see Theorem~\ref{thm:CS}). If $F(r)$ is the subset of operators implementable by a circuit with $r$ $CX$ gates, then $F(1)=\frac{2m}{d} \cdot F(0)$ (see Theorem~\ref{thm:CSCX}).*
- **Note**: Besides omitting cardinality notation $|\cdot|$, the equality $|H(1)| = 2 |H(0)|$ on $n = 2$ qubits does not hold for all $m > 0$. The two-qubit $CS$ gate has order $m / d$, so when $m / d \le 2$ (namely $m \in \{1, 2, 4\}$), $CS_{0,1}^{-1} = CS_{0,1}$, causing the $e = +1$ and $e = -1$ cosets to coincide and giving $|H(1)| = |H(0)|$ instead of $2 |H(0)|$. At $m = 4$ ($d = 2$, $m/d = 2$), $|H(0)| = |H(1)| = 64 \ne 128$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2006_12042.erratum_rem_hSet_m4` ($|H(0)| = |H(1)| = 64 \ne 128$ at $m = 4$),
  - `Papers.arxiv_2006_12042.erratum_rem_hSet_le_two` (counterexample to $|H(1)| = 2|H(0)|$ whenever $0 < m$ and $m / \gcd(m, 2) \le 2$).
- **Repairs**:
  - Exact sharp characterization: `Papers.arxiv_2006_12042.rem_hSet_two_one_iff` ($|H(1)| = 2 |H(0)| \iff 3 \le m / \gcd(m, 2)$), with `card_hSet_two_one_of_le_two` for $m / \gcd(m, 2) \le 2$.
  - For $F(1)$, $|F(1)| = \frac{2m}{\gcd(m, 2)} |F(0)|$ holds unconditionally for all $0 < m$ (`Papers.arxiv_2006_12042.rem_fSet_two_one`).

---

### 3. Theorem 1: Signed Exponent Set Equality and Strict Bound in Proof (`CNOT_Dihedral_CS_general_paper_final.tex:185, 442`)

- **Compiled claims (`CNOT_Dihedral_CS_general_paper_final.tex:185, 442`, `arXiv:2006.12042v1`)**:
  1. Line 185 writes the set equality
     $$e \in \{0, 1, \dots, m/d - 1\} = \{0, \pm 1, \pm 2, \dots, \pm \lceil (m - d) / (2d) \rceil\}.$$
  2. Line 442 in the proof of Theorem 1 writes:
     > *Since $CS$ is of order $m/d$ then necessarily $r < \lceil \frac{m-d}{2d} \rceil$.*
- **Notes**:
  1. As subsets of $\mathbb{Z}$, $\{0, \dots, m/d - 1\}$ and $\{e \in \mathbb{Z} : |e| \le \lceil (m-d)/(2d) \rceil\}$ are never equal when $m/d \ge 2$ (for example $-1$ belongs to the right-hand side and not the left-hand side, and when $m/d$ is even the cardinalities differ: at $m = 8, d = 2$, $|\{0, 1, 2, 3\}| = 4 \ne 5 = |\{-2, -1, 0, 1, 2\}|$). The intended meaning is equality modulo $m/d$ (i.e. $CS_{0,1}^e = CS_{0,1}^{e'}$).
  2. The inequality in line 442 must be non-strict ($r \le \lceil (m-d)/(2d) \rceil$), because when $q = m/d \ge 3$ the operator $CS_{0,1}^{\lfloor q/2 \rfloor}$ requires $\lfloor q/2 \rfloor = \lceil (m-d)/(2d) \rceil$ gates in $H(r)$. Specifically, at $m = 8$ we have $\lceil (8-2)/4 \rceil = 2$ and $CS_{0,1}^2 \in H(2) \setminus (H(0) \cup H(1))$, and at $m = 3$ we have $\lceil (3-1)/2 \rceil = 1$ and $CS_{0,1} \in H(1) \setminus H(0)$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2006_12042.erratum_thmCS_set_ne` ($\mathrm{Set}\,\mathbb{Z}$ inequality for all $m/d \ge 2$),
  - `Papers.arxiv_2006_12042.erratum_thmCS_m8_card_ne` (cardinality $4 \ne 5$ at $m = 8$),
  - `Papers.arxiv_2006_12042.erratum_thmCS_strict_bound_m8` ($CS_{0,1}^2 \in H(2)$ yet $\notin H(r)$ for all $r < 2$),
  - `Papers.arxiv_2006_12042.erratum_thmCS_strict_bound_m3` ($CS_{0,1} \in H(1)$ yet $\notin H(r)$ for all $r < 1$).
- **Formalization**:
  - Modular signed-exponent equivalence: `Papers.arxiv_2006_12042.thm_CS_signed_exponent`.
  - General minimal-$CS$ count signed-exponent optimality: `Papers.arxiv_2006_12042.thm_CS_signed_exponent_min_cs`.

---

### 4. Section 2: Phase Formula Typo for $T(m)$ (`CNOT_Dihedral_CS_general_paper_final.tex:278`)

- **Compiled claim (`CNOT_Dihedral_CS_general_paper_final.tex:278` vs. line `120`, `arXiv:2006.12042v1`)**:
  - Section 1 (`CNOT_Dihedral_CS_general_paper_final.tex:120`) defines $T(m) = \begin{pmatrix} 1 & 0 \\ 0 & e^{2\pi i / m} \end{pmatrix}$.
  - Section 2 (`CNOT_Dihedral_CS_general_paper_final.tex:278`) writes $T|u\rangle := e^{i\pi u/m}|u\rangle$, omitting the factor of $2$ in the exponent.
- **Note**: For every $m \ge 1$, $e^{i\pi/m} \ne e^{2\pi i / m}$ (the latter being the $(1,1)$ entry `phaseRoot m` of $T(m)$).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2006_12042.erratum_sec2_T_formula`,
  - `Papers.arxiv_2006_12042.erratum_sec2_T_matrix_entry`.

## Source & Attribution

- **Title**: *Synthesis of CNOT-Dihedral circuits with optimal number of two qubit gates*
- **Author(s)**: Shelly Garion, Andrew W. Cross
- **Copyright**: Copyright © 2020 Shelly Garion, Andrew W. Cross (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.12042 (`arXiv:2006.12042v1`); DOI: https://doi.org/10.22331/q-2020-12-07-369; Quantum 4, 369 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Mathematical Contents | Paper Correspondence |
|:--- |:--- |:--- |
| `Gates.lean` | `projUnitary n := U(2^n) / Z(U(2^n))`, roots of unity `phaseRoot`, gates `X, T(m), S(m), Z, CX, CS`, `QubitSpace` bridges | §1 (`L117–169`, ), §2 (`L375`) |
| `Identities.lean` | Single-qubit dihedral isomorphism `singleDihedralSubgroup m ≃* DihedralGroup m`, `localDihedralGroup`, `csDihedralGroup`, `cnotDihedralGroup`, 11 Section 2 gate identities (–, Eqs. (6)–(16) of the paper's 16 numbered equations) | §1 (`L124–169`), §2 (`L292–386`) |
| `Monomial.lean` | Projective monomial unitaries, `localDihedralEquiv` (order `(2m)^n`), phase cross-ratio `diagCrossRatioAt`, `linearPart : G(m) →* GL_n(𝔽_2)`, 6 elements of `GL_2(𝔽_2)` | §2 (`L280–289` monomial/affine action; phase-poly coeff. formula from `[NonCliff]` omitted), §3 uniqueness invariants |
| `Circuits.lean` | `CircuitGate`, `fSet` ($F(r)$), `hSet` ($H(r)$), `fLeSet`, `hasExactCXCountCS`, Theorem 3, amended Corollary 5 bounds, `GL_2(𝔽_2)` lower bounds | §1 (, Cor. 5), §2 (`L390–428`) |
| `TwoQubitCS.lean` | Theorem 1 bijection & order `4m^3/d`, repaired signed-exponent form `thm_CS_signed_exponent`, Lemma 6 | §1 (`L179–186`), §3 (`L430–494`) |
| `TwoQubitClasses.lean` | Lemmas 7–9 (–), canonical 1-, 2-, and 3-`CX` classes, exact counts `8m^3/d`, `8m^3/d`, `4m^3/d`, exact minimal `CX` optimality | §1 (`L197–220`), §3 (`L496–694`) |
| `TwoQubit.lean` | Theorem 2 disjoint partition & exact order `24m^3/d`, Remark 4 sharpness (`\|F(1)\|`, `\|H(1)\| = 2\|H(0)\| ↔ 3 ≤ m/d`) | §1 (`L188–221`, `L256–263`), §3 (`L698–706`) |
| `Errata.lean` | Formal disproofs of Corollary 5 literal bound, Remark 4 at `m = 4`, Theorem 1 set equality / `<` bound, Section 2 `T(m)` typo, `thm_CS_signed_exponent_min_cs`, and `m = 8` benchmark checks | Lines `120, 185, 256–271, 278, 442` |

## Main Declarations (Namespace `Papers.arxiv_2006_12042`)

- **Projective group & gates**: `projUnitary`, `mem_center_unitaryGroup_iff`,
  `projMk_eq_iff_scalar`, `singleDihedralEquiv`, `card_singleDihedralSubgroup`,
  `cnotDihedralGroup_eq_closure_with_CS`, `card_localDihedralGroup`, `linearPart`.
- **General $n$-qubit inductive bounds (Theorem 3, )**:
  `fSet_succ_decomposition`, `card_fSet_succ_le`, `hSet_succ_decomposition`,
  `card_hSet_succ_le`, `card_fSet_le`, `card_fLeSet_le`, `geom_card_fLeSet_le`.
- **Two-qubit canonical forms & optimality**: `csDihedralEquiv`, `card_csDihedralGroup`,
  `thm_CS_signed_exponent`, `thm_CS_signed_exponent_min_cs`, `lem_CS1CX1`,
  `fSet_two_one_eq_classCX1`, `card_classCX1`, `fSet_two_two_subset_cs_union_classCX2`,
  `card_classCX2`, `fSet_two_three_subset_fLeSet_two_union_classCX3`, `card_classCX3`,
  `cnotDihedralGroup_two_eq_union`, `card_cnotDihedralGroup_two`, `thm_CSCX_partition`,
  `rem_fSet_two_one`, `rem_hSet_two_one_iff`.
- **Formalization notes counterexamples & non-vacuity**: `erratum_cor1_fLeSet_two_one_false`,
  `card_fLeSet_one_qubit`, `erratum_cor5_fLeSet_one_false`,
  `erratum_cor1_witness_m8`, `erratum_cor1_minCXCountCS_m8`, `erratum_rem_hSet_m4`,
  `erratum_rem_hSet_le_two`, `erratum_thmCS_set_ne`, `erratum_thmCS_m8_card_ne`,
  `erratum_thmCS_strict_bound_m8`, `erratum_thmCS_strict_bound_m3`,
  `erratum_sec2_T_formula`, `erratum_sec2_T_matrix_entry`, `non_vacuity_benchmark_two_qubit`.
