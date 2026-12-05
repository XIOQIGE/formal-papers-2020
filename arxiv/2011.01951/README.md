# Quantum Reference Frame Transformations as Symmetries and the Paradox of the Third Particle (*Quantum* 5, 530 (2021); `arXiv:2011.01951`)

## Formalization Notes

All theorem, lemma, definition, example, equation, and line numbers below refer to the compiled source `qrf.tex` (*Quantum* 5, 530 (2021), accepted 2021-06-18; `arXiv:2011.01951`, updated 2021-08-21; M. Krumm, P. A. Hoehn, M. P. Mueller). Every clarified hypothesis and statement discrepancy below is backed by a compiling boundary theorem or counterexample and a sharp formulation in `Papers/arxiv_2011_01951/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Example 2 (`qrf.tex:306-315`, line 312): $\mathrm{SU}(2)$-orbit phase invariance

- **Source statement**: Example 2 defines the pure-state family $\mathcal{C}_{\theta, \varphi} := \{\cos\frac{\theta}{2}|\phi_-\rangle + e^{i\varphi}\sin\frac{\theta}{2}|\phi\rangle\otimes|\phi\rangle \mid \|\phi\| = 1\}$ for fixed $\theta \in [0, \pi]$ and $\varphi \in [0, 2\pi)$, and states (`qrf.tex:312`) that $\mathcal{C}$ is the disjoint union of the sets $\mathcal{C}_{\theta,\varphi}$ as $\mathrm{SU}(2)$ orbits.
- **Discrepancy & counterexample**: Because $|\phi\rangle \in \mathbb{C}^2$ ranges over arbitrary unit state vectors rather than projective rays, rescaling $|\phi\rangle \mapsto e^{i(\varphi_1 - \varphi_2)/2}|\phi\rangle$ maps $|\phi\rangle \otimes |\phi\rangle \mapsto e^{i(\varphi_1 - \varphi_2)}|\phi\rangle \otimes |\phi\rangle$ while leaving $|\phi_-\rangle$ unchanged. Thus `twoQubitOrbitClass_eq_of_phase` (`Papers/arxiv_2011_01951/OperationalExamples.lean`) proves `twoQubitOrbitClass θ φ₁ = twoQubitOrbitClass θ φ₂` for all $\theta, \varphi_1, \varphi_2 \in \mathbb{R}$, so the classes are not disjoint across $\varphi$.
- **Formalization**: All remaining claims of Example 2 hold verbatim and are proved in `OperationalExamples.lean`: each $\mathcal{C}_{\theta,\varphi}$ is an exact $\mathrm{SU}(2)$ orbit (`twoQubitOrbitClass_eq_su2_orbit`), $\mathrm{span}\{|\phi_-\rangle, |0, 0\rangle\}$ has complex dimension $2$ (`finrank_twoQubitQubitSubspace`), and $U^\dagger \otimes U^\dagger$ aligns linear superpositions onto that qubit subspace (`exists_specialUnitary_superposition_alignment`).

### 2. Example 6 (`qrf.tex:441-456`): Inversion-swap operator on $\mathbb{Z}_2$

- **Source statement**: In Example 6 (`qrf.tex:452-456`), the unitary two-particle operator $V|g_1, g_2\rangle := |g_2^{-1}, g_1^{-1}\rangle$ is stated not to be a $\mathcal{G}$-system symmetry transformation (violating condition 3 of Definition 4, `qrf.tex:370`).
- **Discrepancy & counterexample**: Whenever every element of $\mathcal{G}$ has order dividing $2$ ($g^2 = 1$, so $g^{-1} = g$), $V$ satisfies all three conditions of Definition 4 and lies in $\mathcal{U}_{\mathrm{sym}}$. In particular, `isGSystemSymmetry_invSwapTwoMat_zmod_two` (`Papers/arxiv_2011_01951/OperationalExamples.lean`) proves `IsGSystemSymmetry (invSwapTwoMat (G := Multiplicative (ZMod 2)))`.
- **Formalization**: `isGSystemSymmetry_invSwapTwoMat_iff` proves `IsGSystemSymmetry (invSwapTwoMat (G := G)) ↔ ∀ g : G, g * g = 1`; thus $V \notin \mathcal{U}_{\mathrm{sym}}$ precisely when $\mathcal{G}$ has an element of order strictly greater than $2$ (for example on $\mathbb{Z}_n$ for every $n \ge 3$, proved in `not_isGSystemSymmetry_invSwapTwoMat_zmod`).

### 3. Theorem 12 (`qrf.tex:582-592`, line 588): Domain guards $N \ge 2$ and $|\mathcal{G}| \ge 2$ for strict subalgebra inclusion

- **Source statement**: Theorem 12 (`qrf.tex:588`) states the strict subalgebra inclusion $\mathcal{A}_{\mathrm{inv}} \subsetneq \mathcal{A}'_{\mathrm{inv}}$.
- **Boundary behavior**: When $N = 1$ (for any finite abelian group $\mathcal{G}$) or $|\mathcal{G}| = 1$ (for any $N \ge 1$), every conditional translation reduces to a global translation, so $\mathcal{A}_{\mathrm{inv}} = \mathcal{A}'_{\mathrm{inv}}$. Both boundary equalities are proved in `invSubalgebra_eq_globalInvSubalgebra_one` and `invSubalgebra_eq_globalInvSubalgebra_of_subsingleton` (`Papers/arxiv_2011_01951/SymmetriesAndInvariants.lean`).
- **Formalization**: The Hilbert-Schmidt orthogonal projection formulas for $\Pi_{\mathrm{inv}}$ and $\Pi'_{\mathrm{inv}}$ hold for all $N \ge 1$ and all finite abelian $\mathcal{G}$, while strict inclusion is proved under the sharp guards `[Nontrivial G]` and `2 ≤ N` in `invSubalgebra_lt_globalInvSubalgebra`.

### 4. Lemma 26 (`qrf.tex:832-842`): Domain guard $N \ge 2$ for generation of $\mathcal{A}_{\mathrm{alg}}$

- **Source statement**: Lemma 26 (`qrf.tex:832-835`) states that $\mathcal{A}_{\mathrm{alg}}$ is the smallest subalgebra of $\mathcal{L}(\mathcal{H}^{\otimes N})$ containing $\Pi_{\mathrm{inv}}(|\psi\rangle\langle\psi|)$ for all alignable states $|\psi\rangle$.
- **Boundary behavior**: The source proof (`qrf.tex:841`) selects distinct relative tuples $\mathbf{h} \neq \mathbf{j} \in \mathcal{G}^{N-1}$, which requires $N \ge 2$ when $|\mathcal{G}| \ge 2$. At $N = 1$, $\mathcal{G}^0$ is a singleton and every alignable twirl $\Pi_{\mathrm{inv}}(|\psi\rangle\langle\psi|) = \frac{\|\psi\|^2}{|\mathcal{G}|}\mathbf{1}$ is a scalar multiple of $\mathbf{1}$, generating only $\mathbb{C}\mathbf{1} \subsetneq \mathcal{A}_{\mathrm{alg}}^{(1)}$. This failure is proved for every nontrivial $\mathcal{G}$ in `adjoin_invTwirlSym_alignable_ne_algSubalgebra_one` (`Papers/arxiv_2011_01951/RelationalObservables.lean`).
- **Formalization**: Both algebra and `⋆`-algebra generation are proved under the sharp guard `2 ≤ N` in `adjoin_invTwirlSym_alignable_eq_algSubalgebra` and `starAdjoin_invTwirlSym_alignable_eq_algSubalgebra`.

### 5. Lemmas 27 and 28 (`qrf.tex:947-987`): Domain guard $N \ge 2$ for uniqueness of invariant embeddings, and index typo in Lemma 28 (`qrf.tex:984`)

- **Source statement**: Lemma 27 (`qrf.tex:947-955`) and Lemma 28 (`qrf.tex:974-987`) assert uniqueness of the unital embeddings $\tilde\Phi^{(1)}$ and $\tilde\Phi^U$ from $\mathcal{A}_{\mathrm{alg}}^{(N)}$ into $\mathcal{A}_{\mathrm{alg}}^{(N+M)}$ satisfying the intertwining relations on $\Pi_{\mathrm{alg}}^{(N)}(\hat e_1 \otimes A_{\bar 1})$; additionally, Lemma 28 (`qrf.tex:984`) writes $\tilde\Phi^U(\Pi_{\mathbf{h};\chi\neq\mathbf{1}}) = \sum_{\mathbf{g}\in\mathcal{G}^N}\Pi_{\mathbf{h},\mathbf{g};\chi\neq\mathbf{1}}$.
- **Boundary behavior & typo**:
  1. As in Lemma 26, the uniqueness argument (`qrf.tex:965-969`) uses $\mathbf{h} \neq \mathbf{j} \in \mathcal{G}^{N-1}$. At $N = 1$ with $|\mathcal{G}| \ge 2$, every operator $\Pi_{\mathrm{alg}}^{(1)}(\hat e_1 \otimes A_{\bar 1})$ is a scalar multiple of $\mathbf{1}$, so every unital `⋆`-homomorphism $\mathcal{A}_{\mathrm{alg}}^{(1)} \to \mathcal{A}_{\mathrm{alg}}^{(1+M)}$ satisfies the intertwining condition. In particular, `exists_ne_firstParticleAlgEmbed_one` and `exists_ne_symAlgEmbed_one` (`Papers/arxiv_2011_01951/InvariantEmbeddings.lean`) construct a distinct scalar-projection `⋆`-homomorphism satisfying the exact intertwining relations of Lemmas 27 and 28 for every nontrivial $\mathcal{G}$ and every $M \in \mathbb{N}$.
  2. In `qrf.tex:984`, the summation domain prints $\mathcal{G}^N$ in place of $\mathcal{G}^M$, whereas the appended coordinates $\mathbf{g}$ lie in $\mathcal{G}^M$ (`symAlgEmbed_nonTrivSectorProj`).
- **Formalization**: Existence, explicit basis formulas (with $\mathbf{g} \in \mathcal{G}^M$), and completely positive unital extensions (`symAlgChannelCP`) are proved for all $N \ge 1$; uniqueness is proved under the sharp guard `2 ≤ N` in `existsUnique_firstParticleAlgEmbed` and `existsUnique_symAlgEmbed`.

### 6. Subsections 4.1, 4.2, and 4.5 (Equations (54), (55), and `qrf.tex:866-882, 1075-1083, 1280, 1293`): Modular wraparound hypotheses for $|\psi\rangle$ and Angelo et al.'s operator $T$

- **Source statement**: For $\mathcal{G} = \mathbb{Z}_n$, Footnote 8 (`qrf.tex:869`) explicitly imposes only $a \neq 0$ (alongside $a, b, c \in \mathbb{Z}_n$, $\theta \in \mathbb{R}$) when stating:
  1. the alignable representation $|\psi\rangle \simeq |\psi'\rangle$ (Equation (54), `qrf.tex:870-873`) and the twirled density operator $\Pi_{\mathrm{inv}}(|\psi\rangle\langle\psi|)$ (Equation (55), `qrf.tex:877-882`);
  2. phase independence of $\mathrm{Trinv}_3^{\mathbf{1}}(|\Psi\rangle\langle\Psi|)$ (`qrf.tex:1075-1083`);
  3. the expectation value $\langle\psi|T|\psi\rangle = \frac{1}{2}e^{i\theta}$ for $T|g_1, g_2\rangle = |g_1 - 2a, g_2 + 2b\rangle$ (`qrf.tex:1280`);
  4. $\Pi_{\mathrm{inv}}(T) = \Pi_{\mathrm{alg}}(T) = \hat\Pi_{\mathrm{phys}}(T) \in \mathcal{A}_{\mathrm{phys}}$ (`qrf.tex:1293`).
- **Discrepancies & counterexamples**:
  1. When $2(a + b) \equiv 0 \pmod n$ — witnessed at $n = 3, a = 1, b = 2, \theta = 0$ where $a \neq 0$ and $2a \neq 0$ both hold — one has $a + b \equiv -(a + b) \pmod 3$. In `paradoxPsi2_counterexample` (`Papers/arxiv_2011_01951/ParadoxStates.lean`), $|\psi\rangle$ is unit-norm yet `¬ IsAlignable ψ`, $|\psi'\rangle$ has norm $\sqrt{2} \neq 1$, and the right-hand side of Equation (55) has trace $4/3 \neq 1 = \mathrm{tr}(\Pi_{\mathrm{inv}}(|\psi\rangle\langle\psi|))$. At the same parameters $n = 3, a = 1, b = 2$, `invTwirlSym_angeloT_counterexample` (`Papers/arxiv_2011_01951/AngeloComparison.lean`) shows $\Pi_{\mathrm{inv}}(T)$, $\Pi_{\mathrm{alg}}(T)$, and $\hat\Pi_{\mathrm{phys}}(T)$ are pairwise distinct and $\Pi_{\mathrm{inv}}(T) \notin \mathcal{A}_{\mathrm{alg}}$.
  2. When $2a \equiv 0 \pmod n$ — witnessed at $n = 4, a = 2, b = 1, c = 0$ where $a \neq 0$ and $2(a + b) \neq 0$ both hold — $a + c \equiv -a + c \pmod 4$, so `invTrace_one_ketBra_paradoxPsi3_two_mul_a_eq_zero_counterexample` (`Papers/arxiv_2011_01951/InvariantTraceExamples.lean`) proves that $\mathrm{Trinv}_3^{\mathbf{1}}(|\Psi\rangle\langle\Psi|)$ distinguishes $\theta = 0$ from $\theta = \pi$ instead of erasing $\theta$.
  3. When $4a \equiv 0$ and $4b \equiv 0 \pmod n$ — witnessed at $n = 4, a = 1, b = 0, \theta = 0$ where $a \neq 0$, $2a \neq 0$, and $2(a + b) \neq 0$ all hold — $|-3a, 3b\rangle = |a, -b\rangle$, and `angeloT_expectation_edge_case` (`Papers/arxiv_2011_01951/AngeloComparison.lean`) shows $\langle\psi|T|\psi\rangle = 1 \neq 1/2$.
- **Adjusted formulations**:
  - Assuming $2(a + b) \neq 0$ in $\mathbb{Z}_n$: `isAlignable_paradoxPsi2`, `pureSymEquiv_paradoxPsi2_paradoxPsi2Aligned`, `invTwirlSym_ketBra_paradoxPsi2` (`ParadoxStates.lean`), and `invTwirlSym_angeloT_eq_physSuperop_iff` (`AngeloComparison.lean`).
  - Assuming $2a \neq 0$ in $\mathbb{Z}_n$: `invTrace_one_ketBra_paradoxPsi3` and `invTrace_one_ketBra_paradoxPsi3_eq_zero` (`InvariantTraceExamples.lean`).
  - Assuming $4a \neq 0 \lor 4b \neq 0$ in $\mathbb{Z}_n$: `inner_paradoxPsi2_angeloT_of_ne` alongside the exact unconditional formula `inner_paradoxPsi2_angeloT` (`AngeloComparison.lean`).

### 7. Example 20 and Subsection 4.2 (`qrf.tex:342, 714-721, 1085-1099`): Center-of-mass invariant trace under unsigned $\mathbb{Z}_n = \{0, \dots, n - 1\}$ representatives

- **Source statement**: With $\mathbb{Z}_n := \{0, 1, \dots, n - 1\}$ (`qrf.tex:342`) and Example 20's shift $g(\mathbf{h}) := -\lfloor \frac{1}{m}\sum_{j=1}^{N-1} m_{j+1} h_j \rfloor$ (`qrf.tex:718`), Subsection 4.2 claims that choosing $m_1 a = m_2 b$ satisfies $\mathrm{Trinv}_3^U(|\Psi\rangle\langle\Psi|) = \Pi_{\mathrm{inv}}(|\psi\rangle\langle\psi|) \sim |\psi\rangle\langle\psi|$ (`qrf.tex:1098`, stating that since $a$ is an integer one can ignore the floor operations).
- **Discrepancy & counterexample**: Using standard non-negative representatives $x \in \{0, \dots, n - 1\}$ (`ZMod.val`, `centerOfMassSymmetry`), `invTrace_centerOfMassSymmetry_counterexample` (`Papers/arxiv_2011_01951/InvariantTraceExamples.lean`) at $n = 5, a = 1, b = 1, c = 0, m = (1, 1)$ satisfies all standing conditions ($a \neq 0, 2a \neq 0, 2(a + b) \neq 0, m_0, m_1 \ge 0, m_0 + m_1 > 0, m_0 a = m_1 b$), yet $j_1 = -(a + b) \equiv 3 \pmod 5$ gives $\lfloor \frac{1}{2} \cdot 3 \rfloor = 1 \not\equiv -1 \pmod 5$, annihilating the coherence cross terms, erasing $\theta$, and falsifying both `qrf.tex:1098` equality and observational equivalence with $|\psi\rangle\langle\psi|$.
- **Formalization**: Replacing unsigned representatives with balanced signed representatives `ZMod.valMinAbs` (`centerOfMassBalancedSymmetry` in `InvariantTraceExamples.lean`), `invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3`, `obsEquiv_invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3`, `pureSymEquiv_of_obsEquiv_invTrace_centerOfMassBalancedSymmetry`, and `invTrace_centerOfMassBalancedSymmetry_ketBra_paradoxPsi3_zero_ne_pi` recover `qrf.tex:1098-1104` whenever $a, b \in \mathbb{Z}$ satisfy $a + b \neq 0$, $2|a + b| < n$, $m_0 + m_1 > 0$, and $m_0 a = m_1 b$.

### 8. Subsection 4.4 (`qrf.tex:1268`): Omitted scalar factor $1/n$

- **Source statement**: In Subsection 4.4 (`qrf.tex:1267-1270`), the middle equality (`qrf.tex:1268`) writes $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|) = \Pi_{\mathrm{phys}}^{(2)} |\psi\rangle\langle\psi| \Pi_{\mathrm{phys}}^{(2)}$, omitting the scalar factor $1/n = \langle c | \Pi_{\mathrm{phys}}^{(1)} | c \rangle$ present in `qrf.tex:1267` and in the $1/(2n^2)$ coefficients of `qrf.tex:1269-1270`.
- **Discrepancy & counterexample**: `relTrace_ketBra_paradoxPsi3_missing_inv_n_counterexample` and `relTrace_ketBra_paradoxPsi3_missing_inv_n_witness` (`Papers/arxiv_2011_01951/RelationalResolution.lean`) prove that for every $n \ge 2$ with $2(a + b) \neq 0$ (witnessed explicitly at $n = 3, a = 1, b = 1, c = 0, \theta = 0$), $\mathrm{tr}(\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|)) = 1/n^2 \neq 1/n = \mathrm{tr}(\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|))$, so the two operators are unequal.
- **Formalization**: `relTrace_ketBra_paradoxPsi3` proves $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|) = \frac{1}{n}\hat\Pi_{\mathrm{phys}}^{(2)}(|\psi\rangle\langle\psi|)$, reconciling `qrf.tex:1267` with `qrf.tex:1269-1270`.

## Source & Attribution

- **Title**: *Quantum reference frame transformations as symmetries and the paradox of the third particle*
- **Author(s)**: Marius Krumm, Philipp A. Hoehn, Markus P. Mueller
- **Copyright**: Copyright © 2021 Marius Krumm, Philipp A. Hoehn, Markus P. Mueller (retained under CC BY 4.0).
- **Source**: *Quantum* 5, 530 (2021) (accepted 2021-06-18); DOI: https://doi.org/10.22331/q-2021-08-27-530; https://arxiv.org/abs/2011.01951 (`arXiv:2011.01951`, updated 2021-08-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, operational examples, lemmas, theorems, and paradoxical/resolution constructions of *Quantum* 5, 530 (2021) (`arXiv:2011.01951`, `qrf.tex`, Sections 2–4) inside `namespace Papers.arxiv_2011_01951`. Section 1 (Introduction), Section 5 (Conclusions), and Assumption 1 (`qrf.tex:184-192`) are conceptual/physical motivation outside formal mathematical claims, while all 34 shared-counter environments of Sections 2–4 (Examples 1–3, 6, 8, 19–20; Definitions 4, 7, 13, 15, 23, 32; Lemmas 5, 9–11, 14, 16–17, 21–22, 26–31; Theorems 12, 18, 24–25, 33–34) together with all Section 4 paradox and resolution calculations are proved cleanly with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Several statements in the source require sharper domain or modular-arithmetic hypotheses (or scalar/index clarifications); each discrepancy is documented with a compiling witness and sharp formulation in `## Formalization Notes`.

## Canonical Carriers & Upstream Libraries

- **Kinematical Hilbert spaces & tensor products**: `EuclideanSpace ℂ (Fin N → G)` and `EuclideanSpace ℂ G`, bridged via `Mathlib.LinearAlgebra.PiTensorProduct.Basis` (`piTensorSystemEquiv`), with inner-product/matrix spaces via `Mathlib.Analysis.InnerProductSpace.PiL2`.
- **Characters & discrete Fourier orthogonality**: `MulChar G ℂ` and `PaperLib.NumberTheory.MulChar.Orthogonality`.
- **Operator subalgebras & quantum information primitives**: `StarSubalgebra` / `NonUnitalStarSubalgebra` (`Mathlib.Algebra.Star.{Subalgebra,NonUnitalSubalgebra}`), `TauCeti.LinearAlgebra.Matrix.Trace.Partial`, `TauCeti.Algebra.Star.Projection.Family`, `TauCeti.Analysis.CStarAlgebra.{CStarMatrix,MatrixOrder}`, `PaperLib.Analysis.OperatorSpace.Choi`, and `PaperLib.InformationTheory.QuantumChannel.Channel`.

## Module Map

Modules under [`Papers/arxiv_2011_01951/`](Papers/arxiv_2011_01951/):

1. [`HilbertSchmidt.lean`](Papers/arxiv_2011_01951/HilbertSchmidt.lean) — $N$-particle Hilbert spaces (`ParticleSpace`, `SystemSpace`), tensor isomorphism (`piTensorSystemEquiv`), configuration kets (`configKet`), ket-bras (`ketBra`), Hilbert-Schmidt inner product and adjoint (`hsInner`, `hsAdjoint`), permutation unitaries (`permMat`), and conjugation channels (`conjAction`, `conjChannel`).
2. [`Defs.lean`](Papers/arxiv_2011_01951/Defs.lean) — Relative coordinates (`relCoord`, `configOfRel`, `relTuple`), global and conditional translations (`globalTransMat`, `condTransMat`), $\mathcal{G}$-system symmetries (Definition 4: `IsGSystemSymmetry`, `IsPhaseSymmetry`), character eigenbasis (`charState`, `charOrthonormalBasis`), and relative/character/relational subspaces (`relSectorProj`, `physSubspace`).
3. [`Subalgebras.lean`](Papers/arxiv_2011_01951/Subalgebras.lean) — Coherent and incoherent group-averaging projectors (`physProj`, `physAvgSym`, `physAvgGlobal`, `physSuperop`, `invTwirlSym`, `invTwirlGlobal`, `algProj`), invariant/relational subalgebras (Definition 7: `invSubalgebra`, `globalInvSubalgebra`, `physSubalgebra`, `algSubalgebra`), and state equivalences (Definition 13: `SymEquiv`, `PureSymEquiv`, `ObsEquiv`).
4. [`SubsystemDefs.lean`](Papers/arxiv_2011_01951/SubsystemDefs.lean) — Particle-$i$ alignment maps (`insertConfig`, `removeConfig`, `alignKet`, `alignOp`), alignability predicates (Definitions 15 and 23: `IsAlignable`, `IsAlignableOp`), and $(N+M)$-particle tensor/partial-trace operators (`tensorMat`, `tensorRightOne`, `partialTraceLast`).
5. [`Symmetries.lean`](Papers/arxiv_2011_01951/Symmetries.lean) — Completeness of $\{\Pi_{\mathbf{h}}\}$, symmetry group characterization (Lemma 5: `symmetrySubgroup`, `condTransMulEquiv`), coherent averaging identity $\Pi_{\mathrm{phys}} = \Pi'_{\mathrm{phys}}$ (Lemma 11), and $\mathcal{H}_{\mathrm{phys}} \simeqₗᵢ[ℂ] \mathcal{H}^{\otimes (N-1)}$ (Lemma 9).
6. [`SymmetriesAndInvariants.lean`](Papers/arxiv_2011_01951/SymmetriesAndInvariants.lean) — Block-diagonal invariant subalgebra decomposition (Lemma 10), twirling projector theorem and strict inclusion $\mathcal{A}_{\mathrm{inv}} \subsetneq \mathcal{A}'_{\mathrm{inv}}$ with $N = 1$ / $|\mathcal{G}| = 1$ sharpness (Theorem 12), and observational equivalence characterization (Lemma 14).
7. [`OperationalExamples.lean`](Papers/arxiv_2011_01951/OperationalExamples.lean) — Section 2.2 examples (Examples 1, 2 with `twoQubitOrbitClass_eq_of_phase`, and 3), Section 3.1 conditional symmetry vs. inversion-swap characterization (Example 6, `invSwapTwoMat`), cyclic Fourier characters (Example 8), and center-of-mass symmetry (Example 20).
8. [`AlignableAndQRF.lean`](Papers/arxiv_2011_01951/AlignableAndQRF.lean) — Non-alignability of $|\mathbf{h};\mathbf{1}\rangle$, unique sector representatives (Lemma 16), uniqueness of aligned descriptions (Lemma 17), QRF transformations (Theorem 18, `qrfTransform`), and the four-particle example (Example 19).
9. [`AlignableCharacterization.lean`](Papers/arxiv_2011_01951/AlignableCharacterization.lean) — Sector-sum characterization of alignable states (Lemma 21), maximal alignable subspace dimension $|\mathcal{G}|^{N-1}$, and relational projection / tomographic completeness (Lemma 22).
10. [`RelationalObservables.lean`](Papers/arxiv_2011_01951/RelationalObservables.lean) — Alignable observable transformations (Theorem 24), relational observable isomorphism (Theorem 25, `relObsStarAlgEquiv`), and generation of $\mathcal{A}_{\mathrm{alg}}$ with $N = 1$ sharpness (Lemma 26).
11. [`AlgProjection.lean`](Papers/arxiv_2011_01951/AlgProjection.lean) — Orthogonal projection API for $\Pi_{\mathrm{alg}}$ onto $\mathcal{A}_{\mathrm{alg}}$ and conditional-translation extraction (`symCondFun`).
12. [`InvariantEmbeddings.lean`](Papers/arxiv_2011_01951/InvariantEmbeddings.lean) — Particle-$1$ embedding $\tilde\Phi^{(1)}$ (Lemma 27), symmetry-indexed unital embeddings $\tilde\Phi^U$ with $N = 1$ non-uniqueness witnesses (Lemma 28), and completely positive extensions $\Phi^U$ (`symAlgChannelCP`).
13. [`InvariantTraces.lean`](Papers/arxiv_2011_01951/InvariantTraces.lean) — Multiplicativity failure of naive projection embeddings (Lemma 29) and properties of symmetry-indexed invariant traces $\mathrm{Trinv}_{(M)}^U$ (Lemma 30).
14. [`RelationalTrace.lean`](Papers/arxiv_2011_01951/RelationalTrace.lean) — Particle-$i$ embeddings, canonical non-unital embedding $\tilde\Phi_{\mathrm{phys}}$ (Lemma 31), relational trace $\mathrm{Trel}_{(M)}$ including universal strict trace decrease outside $\mathcal{A}_{\mathrm{phys}}^{(N \otimes M)}$ (Definition 32, Theorem 33, Equation (86)), conditional relational states (Theorem 34), and basis action (`qrf.tex:1244`).
15. [`ParadoxStates.lean`](Papers/arxiv_2011_01951/ParadoxStates.lean) — Introductory $\mathbb{Z}_n$ QRF example, two- and three-particle paradox states (`paradoxPsi2`, `paradoxPsi3`, `paradoxPsi3Aligned`), counterexample `paradoxPsi2_counterexample` to Equations (54) and (55), sharp alignment/twirl repairs, and standard partial-trace discrepancy.
16. [`InvariantTraceExamples.lean`](Papers/arxiv_2011_01951/InvariantTraceExamples.lean) — Subsection 4.2 applications of $\mathrm{Trinv}_3^U$: particle-$1$ trace (`invTrace_one_ketBra_paradoxPsi3`) with $2a \neq 0$ sharpness witness, unsigned center-of-mass counterexample (`invTrace_centerOfMassSymmetry_counterexample`), and balanced-representative repair (`centerOfMassBalancedSymmetry`).
17. [`RelationalResolution.lean`](Papers/arxiv_2011_01951/RelationalResolution.lean) — Subsection 4.4 general $(N+M)$-particle product relational trace, explicit $\mathrm{Trel}_3(|\Psi\rangle\langle\Psi|)$ evaluation, missing-$1/n$ counterexample and repair (`relTrace_ketBra_paradoxPsi3_missing_inv_n_counterexample`), conditional state recovery, and phase preservation.
18. [`AngeloComparison.lean`](Papers/arxiv_2011_01951/AngeloComparison.lean) — Subsection 4.5 analysis of Angelo et al.'s operator $T$ (`angeloT`): expectation value with $4a \neq 0 \lor 4b \neq 0$ sharpness witness, Fourier action (Equation (93)), projection equality iff $2(a + b) \neq 0$ (`invTwirlSym_angeloT_counterexample`), and three-particle shift non-uniqueness from $T_{\mathrm{inv}}$.

## Verification

Verified under Lean `v4.36.0` with `warningAsError = true` and `0` `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build --no-ansi -q Papers_arxiv_2011_01951
```
