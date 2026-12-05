# Maximal Lie Subalgebras of Locally Nilpotent Derivations (`arXiv:2002.02745v1`)

- **Author**: Alexander Skutin
- **Title**: *Maximal Lie subalgebras of locally nilpotent derivations* (*Максимальные подалгебры Ли среди локально нильпотентных дифференцирований*)
- **Source**: `arXiv:2002.02745v1` (`main.tex`, containing the English Section 1 summary and the complete Russian article; published in English translation in *Sbornik: Mathematics* **212**(2) (2021), 241–249, DOI `10.1070/sm9360`)
- **Module root**: `Papers.arxiv_2002_02745` (`Papers/arxiv_2002_02745/`)

## Formalization Notes

**Paper**: Alexander Skutin, *Maximal Lie subalgebras of locally nilpotent derivations*, `arXiv:2002.02745v1` (published in *Sbornik: Mathematics* **212**(2) (2021), 241–249, DOI `10.1070/sm9360`).

---

### 1. Omitted Trivial-Kernel Hypothesis $\ker \mathcal{A} = \mathbb{K}$ in Lemma 6

- **Source location (`arXiv:2002.02745v1`)**: Russian Section 2 (*Используемые утверждения*), Lemma 6 (`\begin{lm} ... \end{lm}`, `main.tex`, lines 198–206); invoked in Russian Section 4, proof of Theorem 4 (`main.tex`, line 274).
- **Statement in `arXiv:2002.02745v1`**: For a commutative domain $B$ of finite transcendence degree over a characteristic-zero field $\mathbb{K}$, Lemma 6 states that every commutative Lie subalgebra $\mathcal{A}$ contained in $\mathrm{LND}(B)$ is finite-dimensional over $\mathbb{K}$ of dimension at most $\mathrm{tr.deg}_{\mathbb{K}}(B)$, citing the bound $\le \mathrm{tr.deg}_{\mathbb{K}}(B)$ on linearly independent locally nilpotent derivations of $B$.
- **Note**: Up to $\mathrm{tr.deg}_{\mathbb{K}}(B)$ derivations of $B$ can be linearly independent over the fraction field $\mathrm{Frac}(B)$, whereas over the base field $\mathbb{K}$ a commutative Lie subalgebra $\mathcal{A} \subseteq \mathrm{LND}(B)$ whose joint kernel $\ker \mathcal{A} = \bigcap_{D \in \mathcal{A}} \ker D$ strictly contains $\mathbb{K}$ can have arbitrary finite or infinite $\mathbb{K}$-dimension. For instance, on $B = \mathbb{Q}[x_1, x_2]$ ($\mathrm{tr.deg}_{\mathbb{Q}}(B) = 2$), the commutative Lie subalgebra
  $$\mathcal{A} = \mathbb{Q}[x_1]\,\partial x_2 = \left\{\, f(x_1)\,\frac{\partial}{\partial x_2} \;\middle|\; f \in \mathbb{Q}[x_1] \,\right\} \subseteq \mathrm{LND}(\mathbb{Q}[x_1, x_2])$$
  (an instance of the abelian subalgebra $(\ker D) D$ studied in Section 3, Theorem 2) satisfies every standing assumption of `arXiv:2002.02745v1`, yet is infinite-dimensional over $\mathbb{Q}$, and its finite-dimensional Lie subalgebra $\mathrm{span}_{\mathbb{Q}}\{\partial x_2,\, x_1 \partial x_2,\, x_1^2 \partial x_2\}$ has dimension $3 > 2 = \mathrm{tr.deg}_{\mathbb{Q}}(\mathbb{Q}[x_1, x_2])$.
- **Impact on downstream results**: None. Lemma 6 is used once in `arXiv:2002.02745v1`, near the end of the proof of Theorem 4 (`main.tex`, line 274), after localizing at $\ker \mathcal{A} \setminus \{0\}$ so that $\ker \mathcal{A} = \mathbb{K}$. There Lemma 6 is applied to the restricted abelian Lie algebra $\mathcal{A}|_{\ker \mathcal{A}^{(1)}} \subseteq \mathrm{LND}(\ker \mathcal{A}^{(1)})$, whose joint kernel in $\ker \mathcal{A}^{(1)}$ is $\ker \mathcal{A}^{(1)} \cap \ker \mathcal{A} = \mathbb{K}$. Consequently, Theorem 4 and all subsequent results in Sections 4–6 hold unconditionally as stated.
- **Lean counterexamples and amended theorem** (`Papers/arxiv-2002.02745/AbelianBound.lean`):
  - Infinite-dimensional counterexample on `MvPolynomial (Fin 2) ℚ`: `Derivation.x0PolyPderivX1LieSubalgebra`, `Derivation.not_finite_x0PolyPderivX1LieSubalgebra`, and `LieSubalgebra.exists_abelian_isLND_not_finite_and_trdeg_lt_aleph0`.
  - Finite-dimensional dimension-exceeding counterexample on `MvPolynomial (Fin 2) ℚ`: `Derivation.x0QuadraticPderivX1LieSubalgebra`, `Derivation.trdeg_lt_finrank_x0QuadraticPderivX1LieSubalgebra`, and `LieSubalgebra.exists_abelian_isLND_finite_and_trdeg_lt_finrank`.
  - Amended Lemma 6 under $\ker \mathcal{A} = \mathbb{K}$ (`Derivation.setKerSubalgebra (𝒜 : Set _) = ⊥`): `LieSubalgebra.finite_and_finrank_le_trdeg_of_isLieAbelian` (`Module.Finite K 𝒜 ∧ Module.finrank K 𝒜 ≤ (Algebra.trdeg K B).toNat`), accompanied by unconditional set-level local nilpotency `LieSubalgebra.isLocallyNilpotentSet_of_isLieAbelian`.

## Source & Attribution

- **Title**: *Maximal Lie subalgebras of locally nilpotent derivations*
- **Author(s)**: Alexander Skutin
- **Copyright**: Copyright © 2020 Alexander Skutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.02745 (`arXiv:2002.02745v1`); DOI: https://doi.org/10.1070/SM9360
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, and corollary in `arXiv:2002.02745v1` (strictly preceding `\end{document}`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No `megatheorem` axioms and no open-conjecture assumptions are used.

Let $\mathbb{K}$ be a field of characteristic zero (`[Field K] [CharZero K]`) and $B$ be a commutative $\mathbb{K}$-domain (`[CommRing B] [IsDomain B] [Algebra K B]`) of finite transcendence degree (`Algebra.trdeg K B < Cardinal.aleph0`). The paper resolves two questions posed by G. Freudenburg (*Algebraic Theory of Locally Nilpotent Derivations*, 2006, 11.7, p. 238) concerning the triangular Lie subalgebra
$$\mathfrak{T}_n = \mathbb{K}\partial x_1 \oplus \mathbb{K}[x_1]\partial x_2 \oplus \dots \oplus \mathbb{K}[x_1, \dots, x_{n-1}]\partial x_n \subseteq \mathrm{Der}_{\mathbb{K}}(\mathbb{K}[x_1, \dots, x_n])$$
among Lie subalgebras contained in $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$:

1. **Freudenburg's Conjecture 1 holds for all $n \ge 0$** (`Derivation.maximal_isLND_triangularLieSubalgebra` / `Derivation.freudenburgConjecture1`): $\mathfrak{T}_n$ is a maximal Lie subalgebra contained in $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$.
2. **Freudenburg's Conjecture 2 fails for $n = 3$ and every $n > 2$** (`Derivation.not_freudenburgConjecture2_three` and `Derivation.not_freudenburgConjecture2_of_gt_two`): extending the abelian Lie subalgebra $(\ker D) D$ of Weitzenböck's locally nilpotent derivation $D = x\partial_y + y\partial_z$ produces a maximal Lie subalgebra of $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$ not conjugate to $\mathfrak{T}_n$ by any $\mathbb{K}$-algebra automorphism.
3. **Trivial-kernel conjugacy characterization (Theorem 1)** (`LieSubalgebra.areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot`): a maximal Lie subalgebra $\mathcal{A}$ of $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$ is conjugate to $\mathfrak{T}_n$ by a $\mathbb{K}$-algebra automorphism if and only if $\ker \mathcal{A} = \bigcap_{D \in \mathcal{A}} \ker D = \mathbb{K}$. More generally, any Lie subalgebra $\mathcal{A} \subseteq \mathrm{LND}(B)$ with $\ker \mathcal{A} = \mathbb{K}$ forces $B = \mathbb{K}[x_1, \dots, x_n]$ with $\mathcal{A} \subseteq \mathfrak{T}_n$ (Theorem 6, `LieSubalgebra.exists_polynomial_generators_of_isLND`).

One omitted hypothesis ($\ker \mathcal{A} = \mathbb{K}$) in Lemma 6 of `arXiv:2002.02745v1` is documented with counterexamples on $\mathbb{Q}[x_1, x_2]$ and a sharp amended theorem in `## Formalization Notes`. In Theorem 2 (`main.tex`, line 214), the tacit nonvanishing and positive-variable assumptions $D \ne 0$ and $n \ge 1$ used in the first sentence of the proof are made explicit via `(hne : D ≠ 0)` on `MvPolynomial (Fin (n + 1)) K`, alongside the unconditional equivalence `Derivation.kerSmulLieSubalgebra_le_triangular_iff` covering $D = 0$.

## Module Organization and Source Mapping

| Source section / item (`main.tex` lines) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| English §1 & Russian §1: Conjectures 1–2, Theorem 1 (L63–119) | `MaximalSubalgebras.lean`, `Counterexample.lean` | `Derivation.FreudenburgConjecture1`, `Derivation.FreudenburgConjecture2`, `LieSubalgebra.areAlgConj_triangularLieSubalgebra_of_ker_eq_bot`, `LieSubalgebra.areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot` |
| Russian §2: Definitions 1–2, Lemmas 1, 2, 4 (L121–166, L177–185) | `LocallyNilpotentSet.lean` | `Module.End.IsLocallyNilpotent`, `Module.End.IsLocallyNilpotentSet`, `Module.End.IsLocallyNilpotentSet.exists_notMem_and_mapsTo`, `Module.End.IsLocallyNilpotentSet.insert_of_commutator_mem`, `Derivation.IsLocallyNilpotentSet`, `Derivation.IsLocallyNilpotentSet.union_of_finite_lie_mem`, `Derivation.conjLieEquiv`, `LieSubalgebra.IsLND`, `LieSubalgebra.AreAlgConj` |
| Russian §2: Lemma 3 & derived length of $\mathfrak{T}_n$ (L167–176, L261, L274) | `TriangularLie.lean` | `Derivation.triangularLieSubalgebra`, `Derivation.triangularCoordEquiv`, `Derivation.isLocallyNilpotentSet_triangularLieSubalgebra`, `Derivation.derivedLength_triangularLieSubalgebra` |
| Russian §2: Lemma 5 & localization of derivation kernels (L187–197) | `KernelTranscendence.lean` | `Derivation.setKerSubalgebra`, `Derivation.mem_setKerSubalgebra_of_isAlgebraic`, `Derivation.exists_finset_setKerSubalgebra_eq`, `Derivation.exists_tuple_kerSubalgebra_eq`, `Subalgebra.trdeg_add_trdeg_locDomain`, `Derivation.localizeSubalgebra` |
| Russian §2: Lemma 6 (L198–206) | `AbelianBound.lean` | `LieSubalgebra.finite_and_finrank_le_trdeg_of_isLieAbelian`, `LieSubalgebra.isLocallyNilpotentSet_of_isLieAbelian`, `Derivation.not_finite_x0PolyPderivX1LieSubalgebra`, `Derivation.trdeg_lt_finrank_x0QuadraticPderivX1LieSubalgebra` |
| Russian §3: Theorem 2 & Corollary 1 (L211–227) | `TriangularLie.lean`, `Counterexample.lean` | `Derivation.kerSmulLieSubalgebra`, `Derivation.kerSubalgebra_eq_and_exists_smul_pderiv_last`, `Derivation.kerSmulLieSubalgebra_le_triangular_iff`, `Derivation.weitzenboeckDeriv`, `Derivation.kerSubalgebra_weitzenboeckThree`, `Derivation.adjoin_kerSubalgebra_weitzenboeckThree_ne_top`, `Derivation.not_freudenburgConjecture2_three`, `Derivation.not_freudenburgConjecture2_of_gt_two` |
| Russian §4: Theorem 3, Corollary 2, Theorem 5 (L229–263, L279–287) | `PolynomialRealization.lean` | `Derivation.exists_polynomial_generators_of_isLocallyNilpotentSet`, `Derivation.exists_algEquiv_mvPolynomial_triangular_of_isLocallyNilpotentSet`, `Derivation.kerSmulSetLieSpan`, `Derivation.isSolvable_and_isLocallyNilpotentSet_kerSmulSetLieSpan`, `Derivation.isLocallyNilpotentSet_ad` |
| Russian §4: Theorem 4 & Corollary 3 (L264–278) | `FiniteSubsets.lean` | `Derivation.isLocallyNilpotentSet_iff_forall_finite`, `Derivation.isLocallyNilpotentSet_iUnion_of_monotone`, `Derivation.isLocallyNilpotentSet_sUnion_of_isChain` |
| Russian §5 & §6: Proposition 1, Theorem 6, Theorem 7 (L288–309, L330–341) | `MaximalSubalgebras.lean` | `LieSubalgebra.isLocallyNilpotentSet_of_isLND`, `LieSubalgebra.isSolvable_of_isLND`, `LieSubalgebra.exists_polynomial_generators_of_isLND`, `LieSubalgebra.exists_algEquiv_mvPolynomial_triangular_of_isLND`, `Derivation.maximal_isLND_triangularLieSubalgebra`, `Derivation.freudenburgConjecture1` |
