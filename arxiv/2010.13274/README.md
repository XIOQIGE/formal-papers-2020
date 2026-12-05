# Presentations of Coxeter Groups of Type $A$, $B$, and $D$ Using Prefix-Reversal Generators

Lean 4 formalization of the preprint *"Presentations of Coxeter groups of type $A$, $B$, and $D$ using prefix-reversal generators"* by Saúl A. Blanco and Charles Buehrle (`arXiv:2010.13274`).

## Formalization Notes

**Paper**: Saúl A. Blanco and Charles Buehrle, *"Presentations of Coxeter groups of type $A$, $B$, and $D$ using prefix-reversal generators"*, `arXiv:2010.13274` (https://arxiv.org/abs/2010.13274).

### 1. Missing Exponent $2$ in the Type-$B_n$ Coxeter Relator `(Cb1)`

- **Source location**: `arXiv:2010.13274`, Section 2 (`main.tex`, lines 194–201, ).
- **Note**: In the displayed list of standard Coxeter relators for $B_n$, item `(Cb1)` is printed as
  $$s_i, \quad \text{for } i \in [0, n-1],$$
  omitting the exponent $2$ on $s_i$, followed by the isomorphism claim
  $$B_n \cong \langle s_0, s_1, \dots, s_{n-1} \mid (\mathrm{Cb1}), (\mathrm{Cb2}), (\mathrm{Cb3}), (\mathrm{Cb4}) \rangle.$$
  The intended relator is $s_i^2$ for $i \in [0, n-1]$, as indicated in the preceding paragraph (`main.tex`, line 184: *"The only other relators for Coxeter group are that $s_i^2$ for any generator $s_i \in S$"*), in the analogous involution relators `(Ca1)` and `(Cd1)`–`(Cd2)`, and in the proof of the $B_n$ presentation (`main.tex`, lines 688–691, where $s_i^2 = e$ is derived for `(Cb1)`). Under the standard group-presentation definition in Section 2 (`main.tex`, lines 169–170), taking the un-squared generators $s_i$ literally as defining relators forces every generator to equal the identity and collapses the presented group to the trivial group, whereas $|B_n| = 2^n n! \ge 384$ for $n > 3$.
- **Lean counterexample on canonical carriers**:
  - `Papers.arxiv_2010_13274.coxeterRelatorsBLiteral` (`Papers/arxiv_2010_13274/Defs.lean`): defines the literal relator set on `Fin n` with un-squared `FreeGroup.of ⟨i, hi⟩` in `(Cb1)`.
  - `Papers.arxiv_2010_13274.subsingleton_presentedGroup_coxeterRelatorsBLiteral`: proves `Subsingleton (PresentedGroup (coxeterRelatorsBLiteral n))` for every `n : ℕ`.
  - `Papers.arxiv_2010_13274.isEmpty_coxeterRelatorsBLiteral_mulEquiv_signedPerm`: proves `IsEmpty (PresentedGroup (coxeterRelatorsBLiteral n) ≃* SignedPerm n)` under the paper's standing hypothesis `3 < n`.
- **Formalized statement**:
  - `Papers.arxiv_2010_13274.coxeterRelatorsB`, `Papers.arxiv_2010_13274.coxeterPresentationB`, and `Papers.arxiv_2010_13274.coxeterPresentedEquivSignedPerm` (`Papers/arxiv_2010_13274/Defs.lean`): replacing $s_i$ by $s_i^2$ in `(Cb1)` yields a canonical group presentation and isomorphism `PresentedGroup (coxeterRelatorsB n) ≃* SignedPerm n` for every `n : ℕ`.

## Source & Attribution

- **Title**: *Presentations of Coxeter groups of type $A$, $B$, and $D$ using prefix-reversal generators*
- **Author(s)**: Saúl A. Blanco, Charles Buehrle
- **Copyright**: Copyright © 2020 Saúl A. Blanco, Charles Buehrle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.13274 (`arXiv:2010.13274`); arXiv math.GR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, standard Coxeter presentations, transition and commutation lemmas, Tietze equivalences, and main prefix-reversal presentation theorems across Sections 1–5 of `arXiv:2010.13274` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero conditional or open-conjecture hypotheses:

- **Canonical group and presentation carriers**:
  - Symmetric group $A_{n-1} = S_n$ modeled as `Equiv.Perm (Fin n)`.
  - Hyperoctahedral (signed symmetric) group $B_n$ modeled as `SignedPerm n`.
  - Even-signed hyperoctahedral subgroup $D_n \le B_n$ modeled as `SignedPerm.typeDSubgroup n`.
  - Finite group presentations, presented groups, and Tietze transformations modeled via `Group.Presentation`, `PresentedGroup`, and `PresentedGroup.IsFiniteTietzeEquiv`.
- **Indexing conventions**:
  - Lean permutation carriers are `0`-indexed on `Fin n`: in $S_n$, `adjTransposition i` (`i : Fin (n - 1)`) represents $s_{i+1}$ and `prefixReversalA i` represents $r_{i+2}$ ($k = i + 2 \in [2, n]$); in $B_n$, `coxeterGenB i` (`i : Fin n`) represents $s_i$ ($i \in [0, n - 1]$) and `prefixReversalB i` represents $r_{i+1}$ ($k = i + 1 \in [1, n]$); in $D_n$, `GenD n` consists of `GenD.r2Bar` ($\overline{r}_2 = s_0'$) and `GenD.r i` ($r_{i+2}$ for `i : Fin (n - 1)`).
  - Relator sets (`coxeterRelatorsA`, `coxeterRelatorsB`, `coxeterRelatorsD`, `prefixReversalRelatorsA`, `prefixReversalRelatorsB`, `prefixReversalRelatorsD`) are written directly over the paper's $1$-based integer intervals `Set.Icc` via word constructors `rWordA`, `rWordB`, `r2BarWordD`, and `rWordD`.
  - In Section 4's commutation lemma, where Coxeter generators of $B_n$ are $s_0, \dots, s_{n-1}$, `coxeterB_comm_prefixReversal` proves $s_j r_i = r_i s_j$ across all valid Coxeter indices $j \in [i + 1, n - 1]$ (with specialization `coxeterB_comm_prefixReversal_of_add_two_le` to $j \in [i + 2, n - 1]$), and `coxeterB_mul_prefixReversal_eq` proves $s_k r_\ell = r_\ell s_{\ell - k}$ across $k \in [1, n - 1]$ and $\ell \in [k + 1, n]$.
  - In Section 5, relator `(Rd10)` restricts $k$ to $[3, \ell - 2]$ rather than $[3, \ell - 1]$; `prefixReversalD_conj_rel_of_le_pred` derives the omitted $k = \ell - 1$ conjugation case algebraically from involutivity `(Rd2)`, the length-$7$ step relation `(Rd8)` at $k = 3$ (for $\ell = 4$), and `(Rd10)` at $k = 3$ (for $\ell \ge 5$).

## Module Structure

| Paper section | Module | Main results |
|:--- |:--- |:--- |
| Section 2 (, , –) | `Papers/arxiv_2010_13274/Defs.lean` | Concrete Coxeter and prefix-reversal generators for $S_n$, $B_n$, and $D_n$; standard Coxeter presentations `coxeterPresentationA` and `coxeterPresentationB`; normal-closure equivalence `normalClosure_coxeterRelatorsD`; finiteness of all Coxeter and prefix-reversal relator sets; literal `(Cb1)` counterexample |
| Section 3 | `Papers/arxiv_2010_13274/TypeA.lean` | Transition identities `transition_prefixReversal_eq`, `transition_mul_one_apart`, `transition_mul_two_apart`, `transition_conj_three`; commutation and index-reversal lemmas `coxeter_comm_prefixReversal` and `coxeter_mul_prefixReversal_eq`; presentation `prefixReversalPresentationA`, isomorphism `prefixReversalPresentedEquivPerm`, and Tietze equivalence `isFiniteTietzeEquivA` for $n > 3$ |
| Section 4 | `Papers/arxiv_2010_13274/TypeB.lean` | Cube relation `prefixReversalB_two_three_one_pow_three` ($(r_2 r_3 r_1)^3 = 1$); transition identity `transitionB_prefixReversal_eq`; commutation and index-reversal lemmas `coxeterB_comm_prefixReversal` and `coxeterB_mul_prefixReversal_eq`; presentation `prefixReversalPresentationB`, isomorphism `prefixReversalPresentedEquivSignedPerm`, and Tietze equivalence `isFiniteTietzeEquivB` for $n > 3$ |
| Section 5 | `Papers/arxiv_2010_13274/TypeD.lean` | Standard Coxeter presentation `coxeterPresentationD` ($n \ge 3$); derivation of $k = \ell - 1$ conjugation `prefixReversalD_conj_rel_of_le_pred` and unsigned embedding `embedPermToPresentedD`; presentation `prefixReversalPresentationD`, isomorphism `prefixReversalPresentedEquivTypeD`, and Tietze equivalence `isFiniteTietzeEquivD` for $n > 3$ |
| Umbrella export | `Papers/arxiv_2010_13274.lean` | Re-exports `Defs`, `TypeA`, `TypeB`, and `TypeD` |
