# Factorable Weak Operator-Valued Frames (`arxiv-2011.05875`)

Lean 4 formalization of **arXiv:2011.05875v1** (*Factorable Weak Operator-Valued Frames*) by
K. Mahesh Krishna and P. Sam Johnson.

## Source & Attribution

- **Title**: *Factorable Weak Operator-Valued Frames*
- **Author(s)**: K. Mahesh Krishna, P. Sam Johnson
- **Copyright**: Copyright © 2020 K. Mahesh Krishna, P. Sam Johnson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05875 (`arXiv:2011.05875v1`); arXiv math.FA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and
  proofs in compiled `FACTORABLE.tex` (`arXiv:2011.05875v1`, Sections 1–6) are formalized under
  `namespace Papers.arxiv_2011_05875` using standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s and zero external axioms.
- Results are stated on canonical Hilbert-space, generalized-frame, Hilbert-tensor, and group von
  Neumann algebra carriers from `Mathlib`, `TauCeti`, and `PaperLib/`.
- Paper-independent prerequisite contributed to `PaperLib/`:
  - `PaperLib.Analysis.VonNeumannAlgebra.GroupTensorCommutant`: right group von Neumann algebra
    $\mathscr{R}(G)$, the Tomita–Takesaki commutant identities $\mathscr{L}(G)' = \mathscr{R}(G)$
    and $\mathscr{R}(G)' = \mathscr{L}(G)$, and spatial tensor commutants used in Section 4.
- Minor hypothesis clarifications (explicit convergence, factorability, and Hilbert-space
  nontriviality assumptions) and typographical adjustments (the trailing adjoint `*` on the
  rightmost $S_{A, \Psi}$ in Corollaries 4.4(ii) and 5.6(ii), and projective injectivity in the
  remark after Definition 5.3) are documented with verified Lean witnesses in
  [Formalization Notes](#formalization-notes).

## Module Map

- [TensorAndOVF.lean](Papers/arxiv_2011_05875/TensorAndOVF.lean) — Section 1: tensor coordinate
  embeddings (`l2BasisVec`, `ovfEmbed`, `ovfTensorEquivLp`), sequential SOT convergence
  (`HasSeqSOTSum`), Definitions 1.1–1.3 (`IsOVF`, `ovfAnalysis`), and Theorem 1.4.
- [WeakOVF.lean](Papers/arxiv_2011_05875/WeakOVF.lean) — Section 2 Parts A–B: Definitions 2.1–2.2
  (`IsWeakOVF`, optimal frame bounds, canonical duals), Proposition 2.3
  (`prop23Counterexample_not_summable`), Theorem 2.4, Definition 2.5 (`IsFactorableWeakOVF`),
  Example 2.6, Theorem 2.7 (`nonFactorableExample_isWeakOVF_not_isFactorable`), Definition 2.8
  (`IsRieszFactorableWeakOVF`, `IsOrthonormalFactorableWeakOVF`), and Lemma 2.11.
- [Dilation.lean](Papers/arxiv_2011_05875/Dilation.lean) — Section 2 Part C1: biorthonormality
  (Proposition 2.9), classical Naimark–Han–Larson dilation (Theorem 2.10), operator
  Naimark–Han–Larson dilation (Theorem 2.12), Holub-type tensor-coordinate characterizations
  (Theorem 2.13, Corollaries 2.14–2.15), and Christensen–Sun operator-ONB parameterizations
  (Definition 2.16, Example 2.17, Theorem 2.18, Corollary 2.19).
- [Equivalence.lean](Papers/arxiv_2011_05875/Equivalence.lean) — Section 3: right-operator
  similarity (Definition 3.1, `IsSimilarFactorableWeakOVF`), analysis/idempotent invariance
  (Lemma 3.2), operator classification (Theorem 3.3), uniqueness of canonical duals among similar
  duals (Corollary 3.4), and Parseval similarity normalizations.
- [DualAndOrthogonal.lean](Papers/arxiv_2011_05875/DualAndOrthogonal.lean) — Section 2 Part C2 &
  Section 3: four-way synthesis/analysis characterizations (Theorem 2.20), Li dual parameterization
  (Lemmas 2.21–2.22, Theorem 2.23), orthogonality of weak OVFs (Definition 2.24), non-orthogonality
  of similar factorable weak OVFs (Corollary 3.5), Parseval interpolation (Proposition 2.25), and
  orthogonal Hilbert direct sums (Proposition 2.26, `ovfDirectSumOp`).
- [DiscreteGroups.lean](Papers/arxiv_2011_05875/DiscreteGroups.lean) — Section 4: left/right
  regular representations (`l2LeftRegular`, `l2RightRegular`), operator frame generators
  (Definition 4.1, `IsGroupOVFGenerator`, `IsParsevalGroupOVFGenerator`), commutant and spatial
  tensor membership (Proposition 4.2), translation-invariance characterization (Theorem 4.3),
  Corollary 4.4(i)–(ii) (`cor44ii_literal_counterexample`), and a non-abelian `Equiv.Perm (Fin 3)`
  witness.
- [GroupLikeSystems.lean](Papers/arxiv_2011_05875/GroupLikeSystems.lean) — Section 5 Parts 1–3:
  unitary systems and group-like unitary systems (Definition 5.1, `IsUnitarySystem`,
  `IsGroupLikeUnitarySystem`), corresponding mappings `groupLikePhase` ($f$) and `groupLikeRep`
  ($\sigma$), Proposition 5.2, unitary and regular representations (Definition 5.3,
  `IsGroupLikeUnitaryRep`, `groupLikeLeftRegular`, `groupLikeRightRegular`), and the projective
  injectivity characterization for the remark after Definition 5.3
  (`l804Counterexample_not_isGroupLike_range`).
- [GroupLikeFrames.lean](Papers/arxiv_2011_05875/GroupLikeFrames.lean) — Section 5 Parts 4–5:
  group-like frame generators (Definition 5.4, `IsGroupLikeOVFGenerator`,
  `IsParsevalGroupLikeOVFGenerator`), projective translation-invariance characterization
  (Theorem 5.5), and the line-889 closed-range equivalence
  (`injective_adjoint_ovfAnalysis_iff_surjective`).
- [GroupLikeCorollaries.lean](Papers/arxiv_2011_05875/GroupLikeCorollaries.lean) — Section 5
  Part 6: Corollary 5.6(i)–(ii) left/right dual normalizations (with $S_{A, \Psi}^*$ on the right
  and self-adjoint recovery).
- [GroupLikeExamples.lean](Papers/arxiv_2011_05875/GroupLikeExamples.lean) — Section 5 witnesses
  and boundary examples: Theorem 5.5 `[Nontrivial H₀]` sharpness
  (`thm55Sharpness_not_exists_unitaryRep_trivial`), Corollary 5.6(ii) witness
  (`cor56ii_literal_counterexample`), and the four-element projective Weyl–Pauli witness
  `{I, X, Z, X Z}` (`pauliWitness_nonvacuity`).
- [Perturbations.lean](Papers/arxiv_2011_05875/Perturbations.lean) — Section 6:
  Casazza–Christensen–Kalton Banach perturbation interface (Theorem 6.1), three-parameter
  finite-partial-sum perturbation (Theorem 6.2), quadratic operator-norm `ℓ²` corollary
  (Corollary 6.3), mixed quadratic/weighted-norm perturbation (Theorem 6.4), and an
  infinite-dimensional `lp (fun _ : ℕ ↦ ℂ) 2` witness.

## Formalization Notes

All theorem numbers and line numbers below refer to `FACTORABLE.tex` (`arXiv:2011.05875v1`,
*Factorable Weak Operator-Valued Frames* by K. Mahesh Krishna and P. Sam Johnson).

1. **Proposition 2.3 (`FACTORABLE.tex`, lines 196–209): convergence hypotheses for infinite series.**
   - *Context*: For a weak OVF $(\{A_n\}_n, \{\Psi_n\}_n)$ in $\mathcal{B}(\mathcal{H}, \mathcal{H}_0)$ and vectors $\{y_n\}_n, \{z_n\}_n \subseteq \mathcal{H}_0$ satisfying $h = \sum_{n=0}^{\infty} A_n^* y_n = \sum_{n=0}^{\infty} \Psi_n^* z_n$, Proposition 2.3 states
     $$\sum_{n=0}^{\infty} \langle y_n, z_n \rangle = \sum_{n=0}^{\infty} \langle \widetilde{\Psi}_n h, \widetilde{A}_n h \rangle + \sum_{n=0}^{\infty} \langle y_n - \widetilde{\Psi}_n h, z_n - \widetilde{A}_n h \rangle$$
     without stating convergence of $\sum_{n=0}^{\infty} \langle y_n, z_n \rangle$.
   - *Clarification*: Sequential convergence of $\sum A_n^* y_n$ and $\sum \Psi_n^* z_n$ does not by itself force $\{y_n\}_n$ or $\{z_n\}_n$ to lie in $\ell^2(\mathbb{N}, \mathcal{H}_0)$. For example, on $\mathcal{H} = \mathcal{H}_0 = \mathbb{C}$ with $A_0 = \Psi_0 = I_{\mathbb{C}}$, $A_n = \Psi_n = 0$ for $n \ge 1$, and $y_n = z_n = 1$ for all $n \ge 0$, every stated hypothesis holds with $h = 1$, while $\sum_{n=0}^{m-1} \langle y_n, z_n \rangle = m$ diverges (`Papers.arxiv_2011_05875.prop23Counterexample_not_summable` in `Papers/arxiv_2011_05875/WeakOVF.lean`).
   - *Formalization*: We formalize the unconditional partial-sum difference limit (`IsWeakOVF.tendsto_sum_range_inner_sub_diff`) and canonical-dual energy limit (`IsWeakOVF.tendsto_sum_range_inner_canonicalDual`), the sequential and `tsum` identities under explicit convergence hypotheses (`IsWeakOVF.tendsto_sum_range_inner_diff`, `IsWeakOVF.tsum_inner_eq_add_tsum_inner_sub`), and automatic `Memℓp` summability when $(A, \Psi)$ is a factorable weak OVF with $y, z \in \ell^2(\mathbb{N}, \mathcal{H}_0)$ (`IsFactorableWeakOVF.tsum_inner_eq_add_tsum_inner_sub`) in `Papers/arxiv_2011_05875/WeakOVF.lean`.

2. **Theorem 2.4(iii) (`FACTORABLE.tex`, lines 210–217): nontriviality of $\mathcal{H}$ for optimal positive frame bounds.**
   - *Clarification*: Parts (i) and (ii) hold unconditionally (`IsWeakOVF.canonicalDualWeakOVFA_canonicalDual`, `IsWeakOVF.canonicalDualWeakOVFPsi_canonicalDual`, `IsWeakOVFWithBounds.canonicalDual`). For part (iii), optimal lower and upper positive frame bounds $\|S_{A,\Psi}^{-1}\|^{-1}$ and $\|S_{A,\Psi}\|$ degenerate on the zero space $\mathcal{H} = \{0\}$ (where every $a, b > 0$ is a valid frame bound). Accordingly, `IsWeakOVF.optimalBounds_canonicalDual` in `Papers/arxiv_2011_05875/WeakOVF.lean` carries `[Nontrivial H]`.

3. **Theorem 2.7 (`FACTORABLE.tex`, lines 241–258): implicit factorability hypothesis.**
   - *Clarification*: Immediately following Definition 2.5 and Example 2.6, the statement line of Theorem 2.7 writes "Let $\{A_n\}_n$ be a weak OVF in $\mathcal{B}(\mathcal{H}, \mathcal{H}_0)$", omitting the paired family $\{\Psi_n\}_n$ and the word "factorable", while its conclusions refer to $\theta_A$, $\theta_\Psi^*$, $S_{A, \Psi}$, and $P_{A, \Psi}$. As shown by Example 2.6 (`Papers.arxiv_2011_05875.nonFactorableExample_isWeakOVF_not_isFactorable` in `Papers/arxiv_2011_05875/WeakOVF.lean`), a non-factorable Parseval weak OVF need not have a bounded analysis operator $\theta_A$.
   - *Formalization*: Formalized under `IsFactorableWeakOVF A Ψ` in `Papers/arxiv_2011_05875/WeakOVF.lean`: `IsFactorableWeakOVF.injective_ovfAnalysis` (i), `IsFactorableWeakOVF.surjective_adjoint_ovfAnalysis` (ii), `ovfFrameOp_def` (iii), and `IsFactorableWeakOVF.isIdempotentElem_ovfIdempotent` (iv).

4. **Theorem 2.12 (`FACTORABLE.tex`, lines 285–330): implicit factorability and orthogonal-projection characterization.**
   - *Clarification*: Following Lemma 2.11, Theorem 2.12 operates on a Parseval *factorable* weak OVF (`IsParsevalFactorableWeakOVF`) and uses the orthogonal projection onto $\theta_A(\mathcal{H})$ (`IsStarProjection`, proved equivalent to $\mathrm{range}(\theta_A) = \mathrm{range}(\theta_\Psi)$ in `IsFactorableWeakOVF.range_ovfAnalysis_eq_iff_isStarProjection_ovfIdempotent`). Both the general and range-equality forms are formalized in `Papers/arxiv_2011_05875/Dilation.lean` (`IsParsevalFactorableWeakOVF.exists_orthonormal_dilation`, `IsParsevalFactorableWeakOVF.exists_orthonormal_dilation_of_range_eq`).

5. **Corollary 3.5 (`FACTORABLE.tex`, lines 638–646): nontriviality of $\mathcal{H}$.**
   - *Clarification*: On the zero Hilbert space $\mathcal{H} = \{0\}$, the identity $I_{\mathcal{H}} = 0$ is invertible, so the zero family is simultaneously similar and orthogonal to itself (`Papers.arxiv_2011_05875.isSimilarFactorableWeakOVF_subsingleton_ovfFrameOp_eq_zero` in `Papers/arxiv_2011_05875/Equivalence.lean`). Consequently, `IsSimilarFactorableWeakOVF.not_isOrthogonalFactorableWeakOVF` and `IsSimilarFactorableWeakOVF.not_isOrthogonalWeakOVF` in `Papers/arxiv_2011_05875/DualAndOrthogonal.lean` include the natural assumption `[Nontrivial H]`.

6. **Corollary 4.4(ii) (`FACTORABLE.tex`, lines 730–733 and 742–748): trailing adjoint `*` on rightmost $S_{A, \Psi}$.**
   - *Clarification*: Applying Theorem 4.3 to the Parseval normalization $(\{A_g\}_{g \in G}, \{\Psi_g (S_{A, \Psi}^{-1})^*\}_{g \in G})$ yields $\Psi_g (S_{A, \Psi}^{-1})^* = (\Psi_e (S_{A, \Psi}^{-1})^*) \pi_{g^{-1}}$, and multiplying on the right by $((S_{A, \Psi}^{-1})^*)^{-1} = S_{A, \Psi}^*$ gives
     $$\Psi_g = \Psi_e (S_{A, \Psi}^{-1})^* \pi_{g^{-1}} S_{A, \Psi}^*.$$
     In `FACTORABLE.tex`, both the proof line (line 742, writing $\Psi_g S_{A, \Psi}^{-1}$) and the display (line 730) omit the adjoint `*` on the rightmost $S_{A, \Psi}$. When $S_{A, \Psi}$ is not self-adjoint, the un-starred identity requires $\Psi_e = \Psi_e (S_{A, \Psi}^{-1})^* S_{A, \Psi}$ at $g = e$; on $G = \mathbb{Z}/2\mathbb{Z}$ and $\mathcal{H} = \mathcal{H}_0 = \mathbb{C}$ with $A_g = (i/2) I_{\mathbb{C}}$ and $\Psi_g = I_{\mathbb{C}}$, we have $S_{A, \Psi} = i I_{\mathbb{C}}$ and all three kernel-invariance equations hold while $(S_{A, \Psi}^{-1})^* S_{A, \Psi} = -I_{\mathbb{C}} \ne I_{\mathbb{C}}$ (`Papers.arxiv_2011_05875.cor44ii_literal_counterexample` in `Papers/arxiv_2011_05875/DiscreteGroups.lean`).
   - *Formalization*: `IsFactorableWeakOVF.exists_unitaryRep_right_iff` formalizes the general equivalence with $S_{A, \Psi}^*$, and `IsFactorableWeakOVF.exists_unitaryRep_right_literal_iff_of_isSelfAdjoint` recovers the un-starred formula when $S_{A, \Psi}^* = S_{A, \Psi}$ (`Papers/arxiv_2011_05875/DiscreteGroups.lean`).

7. **Proposition 5.2(i),(iii) (`FACTORABLE.tex`, lines 782–796): nontriviality of the ambient space $\mathcal{K}$.**
   - *Clarification*: On the zero Hilbert space $\mathcal{K} = \{0\}$, scalar multiplication $\alpha \cdot 0 = 0$ is independent of $\alpha \in \mathbb{T}$, so the unit-circle phase $f(U) \in \mathbb{T}$ in $U = f(U) \sigma(U)$ is not uniquely determined. The declarations involving uniqueness and identities of the phase map $f$ (`existsUnique_phase_and_rep`, `groupLikePhase_cocycle`, `groupLikePhase_incl`) in `Papers/arxiv_2011_05875/GroupLikeSystems.lean` therefore include `[Nontrivial K]`.

8. **Remark following Definition 5.3 (`FACTORABLE.tex`, line 804): projective injectivity for $\pi(\mathcal{U})$.**
   - *Clarification*: The unnumbered remark after Definition 5.3 (unused by any subsequent theorem) states that injectivity of a unitary representation $\pi$ ensures $\pi(\mathcal{U})$ is again a group-like unitary system. Definition 5.1(ii) requires distinct elements to have disjoint $\mathbb{T}$-orbits ($\mathbb{T} \pi(U) \ne \mathbb{T} \pi(V)$ for $U \ne V$), whereas injectivity alone only prevents $\pi(U) = \pi(V)$. For example, on $\mathcal{U} = \{I, \mathrm{diag}(1, -1)\}$ on $\mathbb{C}^2$, the injective representation $\pi : \mathcal{U} \to \mathcal{U}(\mathcal{B}(\mathbb{C}))$ sending $I \mapsto 1$ and $\mathrm{diag}(1, -1) \mapsto -1$ has image $\{1, -1\}$, which shares a single $\mathbb{T}$-orbit (`Papers.arxiv_2011_05875.l804Counterexample_not_isGroupLike_range` in `Papers/arxiv_2011_05875/GroupLikeSystems.lean`).
   - *Formalization*: `IsGroupLikeUnitaryRep.isGroupLikeUnitarySystem_range_iff` in `Papers/arxiv_2011_05875/GroupLikeSystems.lean` proves that $\pi(\mathcal{U})$ is a group-like unitary system if and only if $\pi$ is projectively injective ($\alpha \cdot \pi(U) = \pi(V) \implies U = V$).

9. **Theorem 5.5 (`FACTORABLE.tex`, lines 816–889): nontriviality of $\mathcal{K}$ and $\mathcal{H}_0$.**
   - *Clarification*: In the backward implication, deducing $\lambda_U = \lambda_V$ from $\lambda_U \otimes I_{\mathcal{H}_0} = \lambda_V \otimes I_{\mathcal{H}_0}$ uses a nonzero vector $y \in \mathcal{H}_0$ (explicitly assumed in `FACTORABLE.tex`, line 870), and injectivity of the left regular representation $\lambda$ on $\ell^2(\mathcal{U})$ uses `[Nontrivial K]`. On $\mathcal{H}_0 = \mathcal{H} = \{0\}$ with the two-element group-like system $\{I, \mathrm{diag}(1, -1)\}$, the zero family satisfies all other hypotheses while no injective map into $\mathcal{U}(\mathcal{B}(\{0\}))$ exists (`Papers.arxiv_2011_05875.thm55Sharpness_not_exists_unitaryRep_trivial` in `Papers/arxiv_2011_05875/GroupLikeExamples.lean`). Accordingly, `IsParsevalFactorableWeakOVF.exists_groupLikeUnitaryRep_iff` and `IsParsevalFactorableWeakOVF.exists_groupLikeUnitaryRep_iff_of_surjective` in `Papers/arxiv_2011_05875/GroupLikeFrames.lean` include `[Nontrivial K] [Nontrivial H₀]`.

10. **Corollary 5.6(i)–(ii) (`FACTORABLE.tex`, lines 890–926): trailing adjoint `*` on rightmost $S_{A, \Psi}$ and inherited nontriviality hypotheses.**
    - *Clarification*: In Corollary 5.6(ii), the proof (`FACTORABLE.tex`, line 918) already writes $\Psi_U (S_{A, \Psi}^{-1})^* = (\Psi_I (S_{A, \Psi}^{-1})^*) \pi(U)^{-1}$, and solving for $\Psi_U$ gives a trailing adjoint `*` on the rightmost $S_{A, \Psi}$ (omitted in the statement display on line 899). On $\mathcal{U} = \{I, \mathrm{diag}(1, -1)\} \subseteq \mathcal{U}(\mathcal{B}(\mathbb{C}^2))$ with $\mathcal{H} = \mathbb{C}^2$, $\mathcal{H}_0 = \mathbb{C}$, $A_I(x) = i x_0$, $A_Z(x) = i x_1$, $\Psi_I(x) = x_0$, $\Psi_Z(x) = x_1$, the analysis adjoint $\theta_A^*$ is injective, $S_{A, \Psi} = i I_{\mathbb{C}^2}$, and all three projective kernel identities hold, while no unitary representation satisfies the un-starred formula (`Papers.arxiv_2011_05875.cor56ii_literal_counterexample` in `Papers/arxiv_2011_05875/GroupLikeExamples.lean`). Both parts (i) and (ii) also inherit `[Nontrivial K] [Nontrivial H₀]` from Theorem 5.5.
    - *Formalization*: `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_left_iff`, `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_iff` (with $S_{A, \Psi}^*$), and `IsFactorableWeakOVF.exists_groupLikeUnitaryRep_right_literal_iff_of_isSelfAdjoint` (recovering the un-starred display when $S_{A, \Psi}^* = S_{A, \Psi}$) in `Papers/arxiv_2011_05875/GroupLikeCorollaries.lean`.
