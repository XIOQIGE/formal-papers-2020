# Formalization of `arXiv:2011.11225`

Lean 4 formalization of Manik Dhar and Zeev Dvir, *Proof of the Kakeya set conjecture over rings of integers modulo square-free $N$*.

## Source & Attribution

- **Title**: *Proof of the Kakeya set conjecture over rings of integers modulo square-free $N$*
- **Author(s)**: Manik Dhar, Zeev Dvir
- **Copyright**: Copyright © 2021 Manik Dhar, Zeev Dvir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11225 (`arXiv:2011.11225`); DOI: https://doi.org/10.5070/c61055361; Combinatorial Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries of the paper (Sections 1–5) are formalized in Lean 4 with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and no imported external axioms.

Notes on scope:
- Standard positivity and dimension guards (`1 ≤ n`, `1 ≤ N`, and `3 ≤ n` for the Matching Vector lower bound) are stated explicitly in the Lean theorem signatures.
- The general composite-modulus Kakeya conjecture over $\mathbb{Z}/N\mathbb{Z}$ (Conjecture 1.3) remains an open conjecture in the source paper and is formalized as the predicate `Papers.arxiv_2011_11225.KakeyaConjectureZMod`, while its square-free case `SquarefreeKakeyaConjecture` is proved unconditionally in `squarefreeKakeyaConjecture_holds`.

## Formalization Notes

- **Theorem 1.6 (Section 5)**: In the informal proof sketch of Theorem 1.6, $\hat{M}$ is indexed only over projective directions in $\mathbb{P}(\mathbb{Z}/p^k\mathbb{Z})^{n-1}$, which omits rows with $x \equiv 0 \pmod p$ in $W_{p^k, n}$; the Lean proof in `PrimePower.lean` supplies rows for all $x \in (\mathbb{Z}/p^k\mathbb{Z})^n$ using sub-line progressions for $x = p^j b$ ($0 \le j < k$, $b \not\equiv 0 \pmod p$) and a singleton indicator for $x = 0$, proving the paper's stated theorem verbatim.

## Module Architecture

### Reusable Background Modules (`PaperLib/`)

- [`PaperLib/Combinatorics/Additive/FiniteFieldKakeya.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/FiniteFieldKakeya.lean): affine lines `Kakeya.affineLine`, `Kakeya.IsKakeyaSet`, the Dvir–Kopparty–Saraf–Sudan (DKSS 2013) finite-field lower bound `Kakeya.card_ge_of_isKakeyaSet`, and the Saraf–Sudan / Mockenhaupt–Tao upper bound construction `Kakeya.sarafSudanSet`.
- [`PaperLib/LinearAlgebra/Matrix/PointHyperplaneIncidence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/PointHyperplaneIncidence.lean): point–hyperplane incidence matrices `Matrix.pointHyperplane`, linear independence of coordinate-bounded monomial evaluations `Matrix.linearIndependent_monomialEval_zmod` (via `LasonNullstellensatz`), and the prime-field Goethals–Delsarte / MacWilliams–Mann / Smith rank formula `Matrix.rank_pointHyperplane_zmod_prime`.

These build on existing upstream modules `PaperLib.Algebra.MvPolynomial.HasseDeriv`, `PaperLib.Algebra.MvPolynomial.MultiplicityBounds`, `PaperLib.Combinatorics.LasonNullstellensatz`, and `TauCeti`.

### Paper Modules (`Papers/arxiv-2011.11225/`)

- [`Papers/arxiv-2011.11225.lean`](Papers/arxiv_2011_11225/): top-level umbrella re-exporting all five submodules.
- [`Papers/arxiv-2011.11225/Defs.lean`](Papers/arxiv_2011_11225/Defs.lean): projective directions `RingDirection`, Chinese remainder equivalences `ringDirectionProdEquiv`, `IsRingKakeyaSet`, `KakeyaConjectureZMod`, `SquarefreeKakeyaConjecture`, line matrices `lineMatrix`, rank-size bounds (`card_ge_rank_lineMatrix`, `div_le_rank_lineMatrix`), and Cartesian powers `powSet` (`isRingKakeyaSet_powSet`).
- [`Papers/arxiv-2011.11225/Crank.lean`](Papers/arxiv_2011_11225/Crank.lean): Kronecker product multiplication (`kronecker_mul_kronecker`), tensor-product subspace dimension lower bound (`finrank_span_tmul_ge`), and `crank` / `crankSet` inequalities (`crank_mul_le`, `crank_kronecker_ge`).
- [`Papers/arxiv-2011.11225/Warmup.lean`](Papers/arxiv_2011_11225/Warmup.lean): action of $W_{p,n}$ on lines (`vecMul_pointHyperplane_lineIndicator`), prime-field Kakeya bound (`card_ge_choose_of_isKakeyaSet_prime`), and two-prime bound over $\mathbb{Z}/pq\mathbb{Z}$ (`card_ge_choose_mul_pow_of_isRingKakeyaSet_mul_primes`, `exists_const_card_ge_of_isRingKakeyaSet_mul_primes`).
- [`Papers/arxiv-2011.11225/SquarefreeGeneral.lean`](Papers/arxiv_2011_11225/SquarefreeGeneral.lean): Hasse-derivative evaluation maps (`evalMap`, `evalPointMap`), decoding matrices (`decodingMatrix`), inductive `crank` bounds (`rankSizeProject`, `crankCparameterBound`, `crankBparameterBound`), tight square-free lower bound (`card_ge_of_squarefree_isRingKakeyaSet`, `card_ge_div_two_pow_of_squarefree_isRingKakeyaSet`), Saraf–Sudan product upper bound (`exists_isRingKakeyaSet_squarefree_card_le`), and square-free conjecture resolution (`squarefreeKakeyaConjecture_holds`).
- [`Papers/arxiv-2011.11225/PrimePower.lean`](Papers/arxiv_2011_11225/PrimePower.lean): root-of-unity rank reduction (`rank_zmod_le_rank_complex_of_isPrimitiveRoot`), prime-power rank bound (`rank_pointHyperplane_zmod_le_card_of_isRingKakeyaSet`), matching vector families (`MatchingVectorFamily`), matching-vector rank lower bound (`rank_pointHyperplane_ge_of_matchingVector`), Yuan–Guo–Kan construction (`yuanGuoKanFamily`, `exists_matchingVectorFamily_ge`), and combined prime-power lower bound (`card_ge_of_primePow_isRingKakeyaSet_matchingVector`).

## Paper-to-Lean Correspondence

| Paper Reference | Topic | Primary Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 | Kakeya set over $R^n$ | `RingDirection`, `IsRingKakeyaSet` |
| Section 1, Theorem 1.2 | DKSS finite-field bound | `Kakeya.card_ge_of_isKakeyaSet` |
| Section 1, Conjecture 1.3 | Kakeya conjecture over $\mathbb{Z}/N\mathbb{Z}$ | `KakeyaConjectureZMod`, `SquarefreeKakeyaConjecture`, `squarefreeKakeyaConjecture_holds` |
| Section 1, Theorem 1.4 | Tight square-free lower bound | `card_ge_of_squarefree_isRingKakeyaSet`, `card_ge_div_two_pow_of_squarefree_isRingKakeyaSet` |
| Section 1, Theorem 1.5 | Square-free product upper bound | `exists_isRingKakeyaSet_squarefree_card_le` |
| Sections 1 & 5, Theorem 1.6 | Prime-power rank lower bound | `rank_pointHyperplane_zmod_le_card_of_isRingKakeyaSet` |
| Section 2, Definition 2.1 & Lemma 2.2 | Line matrix & rank-size bound | `lineMatrix`, `card_ge_rank_lineMatrix`, `div_le_rank_lineMatrix` |
| Section 2, Definition 2.3 & Theorem 2.5 | Matrix $W_{p,n}$ & $\mathbb{F}_p$-rank | `Matrix.pointHyperplane`, `Matrix.rank_pointHyperplane_zmod_prime` |
| Section 2, Lemma 2.4 & Theorem 2.6 | $W_{p,n}$ line action & prime bound | `vecMul_pointHyperplane_lineIndicator`, `card_ge_choose_of_isKakeyaSet_prime` |
| Section 3, Fact 3.2 & Lemma 3.3 | Kronecker & tensor-span bounds | `kronecker_mul_kronecker`, `finrank_span_tmul_ge` |
| Section 3, Lemma 3.4 & Theorem 3.5 | Cartesian power & $\mathbb{Z}/pq\mathbb{Z}$ bound | `isRingKakeyaSet_powSet`, `exists_const_card_ge_of_isRingKakeyaSet_mul_primes` |
| Section 4, Lemma 4.3 | Multiplicity Schwartz–Zippel | `MvPolynomial.sum_univ_toNat_orderAt_le_totalDegree_mul_pow` |
| Section 4, Lemma 4.5 & Claims 4.6–4.7 | Decoding matrix $C^k_L$ | `evalMap`, `evalPointMap_eq_zero_of_evalLine_eq_zero`, `exists_left_factor_of_ker_le`, `decodingMatrix` |
| Section 4, Definition 4.8 & Lemmas 4.9–4.10 | Matrix-set `crank` bounds | `crank`, `crank_mul_le`, `crank_kronecker_ge` |
| Section 4, Claims 4.11–4.13 | Inductive claims & inequality | `rankSizeProject`, `crankCparameterBound`, `crankBparameterBound`, `finiteK_isRingKakeyaSet_bound` |
| Section 5, Lemmas 5.1 & 5.3, Theorem 5.4 | Complex-to-$\mathbb{F}_p$ rank & MV bound | `rank_zmod_le_rank_complex_of_isPrimitiveRoot`, `MatchingVectorFamily`, `rank_pointHyperplane_ge_of_matchingVector`, `exists_matchingVectorFamily_ge`, `card_ge_of_primePow_isRingKakeyaSet_matchingVector` |
