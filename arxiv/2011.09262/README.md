# Proof Compression and NP Versus PSPACE II: Addendum (`arXiv:2011.09262`)

Lean 4 formalization of *Proof Compression and NP Versus PSPACE II: Addendum* by L. Gordeev and
E. H. Haeusler (`arXiv:2011.09262`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All well-posed definitions, upstream lemmas, and directed Hamiltonian natural-deduction
constructions in the compiled source (`AddendumHamiltonian1.tex`: **Definition 1**,
**Definition 2**, **Lemma 4**, **Definition 6**, **Claim 7**, **Lemma 8**, **Lemma 9**, and
**Corollary 10**) are formalized and proved under standard Lean axioms, while the paper's key
proof-compression claim (**Theorem 3**, `AddendumHamiltonian1.tex:113` and Appendix
`AddendumHamiltonian1.tex:454`) is refuted under standard Lean axioms by
`Papers.arxiv_2011_09262.not_theorem3_compression` and
`Papers.arxiv_2011_09262.not_theorem3_compression_nat`. **Corollary 5**
(`AddendumHamiltonian1.tex:147`, asserting $\mathbf{NP} = \mathbf{coNP}$) depends directly on
refuted Theorem 3 and is omitted accordingly.

## Source & Attribution

- **Title**: *Proof Compression and NP Versus PSPACE II: Addendum*
- **Author(s)**: L. Gordeev, E. H. Haeusler
- **Copyright**: Copyright © 2020 L. Gordeev, E. H. Haeusler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09262 (`arXiv:2011.09262`); DOI: https://doi.org/10.18788/0138-0680.2022.01; Bulletin of the Section of Logic (51), 9 pp. (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 3** (`AddendumHamiltonian1.tex:113`, `arXiv:2011.09262`; restated in Appendix at
  `AddendumHamiltonian1.tex:454`): Refuted under standard Lean axioms by
  `Papers.arxiv_2011_09262.not_theorem3_compression` and
  `Papers.arxiv_2011_09262.not_theorem3_compression_nat`.
  Downstream results not formalized (depend on refuted Theorem 3): Corollary 5 (`AddendumHamiltonian1.tex:147`).

## Formalization Notes

- **Theorem 3 (`AddendumHamiltonian1.tex:113-116` and `AddendumHamiltonian1.tex:454-459`, `arXiv:2011.09262`)**:
  Theorem 3 asserts that in Prawitz's purely implicational minimal natural deduction
  $\mathrm{NM}_\rightarrow$, every quasi-polynomial tree-like proof of $\rho$ (whose height plus
  total weight of distinct formulas is bounded by a polynomial in $\lvert \rho \rvert$) can be
  compressed into a DAG-like $\mathrm{NM}_\rightarrow$-proof of $\rho$ whose total symbol weight
  is polynomial in $\lvert \rho \rvert$. In the Appendix (`AddendumHamiltonian1.tex:464-495`), the
  proposed compression merges identical formulas at each level via a disjunctive multi-premise
  separation rule $(S)$ and then selects a single premise $(R)$ at each $(S)$-node. Because a
  shared node in a DAG-like $\mathrm{NM}_\rightarrow$-deduction is reached along distinct paths
  carrying different sets of discharged assumptions (Definition 2,
  `AddendumHamiltonian1.tex:105-111`), no single premise choice at $(S)$ need remain closed along
  every thread simultaneously.

  In `Papers.arxiv_2011_09262.HrubesDisproof`, we prove under standard Lean axioms
  (`Papers.arxiv_2011_09262.not_theorem3_compression_nat` and
  `Papers.arxiv_2011_09262.not_theorem3_compression`) that Theorem 3 does not hold. Specifically:
  1. For all $2 \le k$ and $k^4 \le n$, Hrubeš's intuitionistic Clique–Coloring tautologies
     $\tau_{n, k}$ (`hrubesTau n k`, after P. Hrubeš, *A lower bound for intuitionistic logic*,
     Annals of Pure and Applied Logic 146(1):72–90, 2007) admit normal, minimal tree-like natural
     deduction proofs of polynomial height (`hrubes_nd_proof`), which translate via Statman's
     implicational translation (`statmanTranslateProof`, after R. Statman, *Intuitionistic
     propositional logic is polynomial-space complete*, Theoretical Computer Science 9:67–72, 1979)
     into normal tree-like $\mathrm{NM}_\rightarrow$-proofs of $(\tau_{n, k})^\star$ with
     quasi-weight at most $142 \lvert (\tau_{n, k})^\star \rvert^4$.
  2. Any DAG-like $\mathrm{NM}_\rightarrow$-proof $G$ of $(\tau_{n, k})^\star$ converts in
     polynomial size into an intuitionistic Frege proof pool for $\tau_{n, k}$
     (`statman_back_translate` in `IntuitionisticFrege.lean`), from which monotone feasible
     interpolation (`hrubes_monotone_circuit_of_pool` in `HrubesInterpolation.lean`) extracts a
     monotone Boolean circuit of size polynomial in $\lvert G \rvert + \lvert \tau_{n, k} \rvert$
     separating $k$-cliques from $(k - 1)$-colorable graphs on $n$ vertices.
  3. By the Razborov–Alon–Boppana monotone circuit lower bound formalized upstream in
     `CslibFrontier` (`Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_size_of_separates`), every
     such separating monotone circuit has size exceeding $2^{2 \lfloor \sqrt{k} \rfloor}$, ruling
     out any polynomial bound at $k = m^2$, $n = m^8$.

- **Corollary 5 (`AddendumHamiltonian1.tex:147-149`, `arXiv:2011.09262`)**:
  Corollary 5 deduces $\mathbf{NP} = \mathbf{coNP}$ exclusively by applying Theorem 3 to the
  quasi-polynomial tree-like proofs constructed in Lemma 4 (`AddendumHamiltonian1.tex:142-149`).
  Because Theorem 3 is refuted above, Corollary 5 is strictly downstream of a refuted claim and is
  not formalized.

## Module Structure

- `Papers/arxiv_2011_09262/Defs.lean`: Tree-like (`NMTree`) and DAG-like (`NMDag`) natural
  deduction for $\mathrm{NM}_\rightarrow$ (Definitions 1 and 2), statements of Theorem 3
  (`Theorem3Compression`, `Theorem3CompressionNat`), and height/normality/minimality and balanced
  conjunction/disjunction eliminations for `Cslib.Logic.PL.NaturalDeduction.Derivation`.
- `Papers/arxiv_2011_09262/HamiltonianND.lean`: Extended $n$-ary $\vee$-elimination
  (`ExtDerivation`), Definition 6 (`HasHamiltonianPath`, `alphaG`, and
  `sat_alphaG_iff_hasHamiltonianPath`), Lemma 8 (`lemma8_pi_p`), Lemma 9 (`lemma9_pi_p_n`),
  Corollary 10 (`corollary10_partial`), and Claim 7 (`claim7_non_hamiltonian_iff`).
- `Papers/arxiv_2011_09262/Statman.lean`: Statman's purely implicational translation
  (`statmanStar`), cubic weight bound (`statmanStar_weight_le`), Prawitz subformula property for
  normal minimal derivations (`statmanTranslateProof_spec`), and Lemma 4
  (`lemma4_hamiltonian_quasi_poly_proof`).
- `Papers/arxiv_2011_09262/IntuitionisticFrege.lean`: Intuitionistic Frege proof systems
  (`IFregeProof`, `IFregePool`), polynomial conversion from DAG-like $\mathrm{NM}_\rightarrow$
  proofs to intuitionistic Frege (`nmdag_to_ifregeProof`), and polynomial back-translation from
  $(\gamma)^\star$ to $\gamma$ (`statman_back_translate`).
- `Papers/arxiv_2011_09262/HrubesInterpolation.lean`: Hrubeš's intuitionistic Clique–Coloring
  tautologies (`hrubesTau`) and monotone feasible interpolation (`hrubes_monotone_circuit_of_pool`)
  producing `Cslib.Circuits.Circuit Monotone.signature` separators.
- `Papers/arxiv_2011_09262/HrubesDisproof.lean`: Polynomial-height normal minimal ND proofs of
  `hrubesTau` (`hrubes_nd_proof`), refutations `not_theorem3_compression_nat` and
  `not_theorem3_compression` under standard Lean axioms, and non-degenerate `Fin 3` joint-hypothesis
  witnesses (`nonvacuity_hamiltonian_and_non_hamiltonian`, `nonvacuity_nmtree_and_nmdag_proof`).
- `Papers/arxiv_2011_09262.lean`: Umbrella module re-exporting all package declarations.

## Main Definitions and Theorems

| Source item (`AddendumHamiltonian1.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`L97-103`) | `Papers.arxiv_2011_09262.ImpFormula`, `Papers.arxiv_2011_09262.NMTree`, `Papers.arxiv_2011_09262.NMTree.quasiWeight`, `Papers.arxiv_2011_09262.NMDag`, `Papers.arxiv_2011_09262.NMDag.weight` | Purely implicational $\mathrm{NM}_\rightarrow$ tree-like and DAG-like deductions, height, distinct-formula weight, quasi-polynomiality, and DAG weight. |
| Definition 2 (`L105-111`) | `Papers.arxiv_2011_09262.NMTree.ThreadsClosed`, `Papers.arxiv_2011_09262.NMTree.IsProof`, `Papers.arxiv_2011_09262.NMDag.UndischargedPath`, `Papers.arxiv_2011_09262.NMDag.IsProof` | Closed maximal root-to-leaf threads and proofhood in tree-like and DAG-like $\mathrm{NM}_\rightarrow$. |
| Theorem 3 (`L113-116`, `L454-459`) | `Papers.arxiv_2011_09262.not_theorem3_compression`, `Papers.arxiv_2011_09262.not_theorem3_compression_nat` | Disproof of Theorem 3 under standard Lean axioms via Hrubeš monotone interpolation and the Razborov–Alon–Boppana monotone circuit lower bound. |
| Lemma 4 (`L134-140`) | `Papers.arxiv_2011_09262.lemma4_hamiltonian_quasi_poly_proof` | Normal quasi-polynomial tree-like $\mathrm{NM}_\rightarrow$-proofs of $\rho_G := (\alpha_G \rightarrow \bot)^\star$ of height $O(\lvert V_G \rvert^3)$ for every finite nonempty non-Hamiltonian digraph $G$. |
| Definition 6 (`L186-213`) | `Papers.arxiv_2011_09262.HasHamiltonianPath`, `Papers.arxiv_2011_09262.alphaG`, `Papers.arxiv_2011_09262.sat_alphaG_iff_hasHamiltonianPath` | Propositional encoding $\alpha_G = A \wedge B \wedge C \wedge D \wedge E$ and classical satisfiability equivalence with directed Hamiltonian paths. |
| Claim 7 (`L245-249`) | `Papers.arxiv_2011_09262.claim7_non_hamiltonian_iff` | Equivalence between non-Hamiltonicity of $G$ and existence of a normal minimal intuitionistic ND proof of $\alpha_G \rightarrow \bot$ of height $\le 10 \lvert V_G \rvert^3 + 11$. |
| Lemma 8 (`L265-277`) | `Papers.arxiv_2011_09262.lemma8_pi_p` | Normal minimal intuitionistic ND refutation $\Pi_p$ of $\bot$ from $\mathcal{X}_p \cup \{\alpha_G\}$ of height $\le 3 \lvert V_G \rvert^2 + 10$. |
| Lemma 9 (`L417-422`) | `Papers.arxiv_2011_09262.lemma9_pi_p_n` | Normal extended-ND deduction $\Pi_p^n$ of $\bot$ from $\{\alpha_G\}$ of height $\le 4 \lvert V_G \rvert^2 + 10$. |
| Corollary 10 (`L447-450`) | `Papers.arxiv_2011_09262.corollary10_partial` | Normal minimal basic-ND proof $\partial$ of $\alpha_G \rightarrow \bot$ of height $\le 10 \lvert V_G \rvert^3 + 11$. |
