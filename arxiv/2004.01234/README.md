# Formalization of *The Ergodic Theorem for Random Walks on Finite Quantum Groups* (`arXiv:2004.01234v2`)

This package contains a Lean 4 formalization of J. P. McCarthy's paper *"The Ergodic Theorem for
Random Walks on Finite Quantum Groups"* (`arXiv:2004.01234v2`, *Communications in Algebra*, 49:9,
2021, 3850–3871), organized across 11 modules under `Papers/arxiv_2004_01234/` inside
`namespace Papers.arxiv_2004_01234`.

## Source & Attribution

- **Title**: *The Ergodic Theorem for Random Walks on Finite Quantum Groups*
- **Author(s)**: J. P. McCarthy
- **Copyright**: Copyright © 2020 J. P. McCarthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.01234 (`arXiv:2004.01234`, formalized version
  `arXiv:2004.01234v2`); DOI: https://doi.org/10.1080/00927872.2021.1908551; *Communications in
  Algebra*, 49:9, (2021) 3850–3871.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, and concrete group and quantum-group
constructions of `arXiv:2004.01234v2` are formalized under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external mathematical axioms or conditional conjecture
hypotheses. Several supporting extensions (including Van Daele's convolution theorem, $L^1$
total-variation and quantum separation-distance monotonicity, $L^2(\pi)$-symmetry and spectral
convergence rates, subgroup maximality above Pal's $\phi_6$, finite simple-group dual subgroup
containment, and Steinberg's quotient-representation coset argument) are also included. Five
statement and notation discrepancies identified in `arXiv:2004.01234v2` are documented with
verified Lean witnesses and amended statements in `## Formalization Notes` below.

## Formalization Notes

Source: J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (*Communications in Algebra*, 49:9, 2021, 3850–3871), compiled file
`main.tex`.

### 1. Section 4, Definition 4.1 (`main.tex:526-531`): Corner Inclusion vs. Corner Equality in $T_\nu$-Cyclic Partitions

- **Compiled statement**: For the stochastic operator $T_\nu$ of an irreducible random walk on a
  finite quantum group $\mathbb{G}$, Definition 4.1 (`main.tex:528`) defines a partition of unity
  $\{p_i\}_{i=0}^{d-1} \subset F(\mathbb{G})$ to be $T_\nu$-cyclic if
  $$T_\nu(p_i F(\mathbb{G}) p_i) = p_{i-1} F(\mathbb{G}) p_{i-1} \pmod{d},$$
  and `main.tex:531` cites Proposition 4.1 of Fagnola and Pellicer (*Commun. Stoch. Anal.*, 3:3,
  2009) as asserting that $\{p_i\}_{i=0}^{d-1}$ is $T_\nu$-cyclic if and only if
  $T_\nu(p_i) = p_{i-1}$.
- **Note**: Definition 4.1 of Fagnola and Pellicer (2009) requires the corner *inclusion*
  $T_\nu(p_i F(\mathbb{G}) p_i) \subseteq p_{i-1} F(\mathbb{G}) p_{i-1}$, which is equivalent to
  $T_\nu(p_i) = p_{i-1}$ for unital Schwarz maps. Under corner-image *equality*, $T_\nu$ must map
  each corner $p_i F(\mathbb{G}) p_i$ surjectively onto $p_{i-1} F(\mathbb{G}) p_{i-1}$, which
  fails when $T_\nu$ averages over a coset of cardinality at least $2$. On the finite group
  $G = \mathbb{Z}/4\mathbb{Z}$ (`Multiplicative (ZMod 4)`) with driving probability
  $\nu = \frac{1}{2}(\delta_1 + \delta_3)$ and two-coset partition $p_0 = \delta_0 + \delta_2$,
  $p_1 = \delta_1 + \delta_3$, the walk is irreducible and periodic ($T_\nu(p_i) = p_{i-1}$), yet
  every function in the image of $T_\nu$ is invariant under translation by $2 \in \mathbb{Z}/4\mathbb{Z}$.
  Consequently $\delta_0 \in p_0 F(G) p_0 \setminus T_\nu(p_1 F(G) p_1)$, and no projection
  partition of unity on $F(\mathbb{Z}/4\mathbb{Z})$ satisfies corner-image equality under $T_\nu$.
- **Witness and formalization**: Verified on `GroupFunctionAlgebra (Multiplicative (ZMod 4))` in
  `Papers.arxiv_2004_01234.erratum_cyclicPartition_corner_eq_counterexample` (`Periodicity.lean`).
  `Papers.arxiv_2004_01234.IsCyclicPartition` adopts Fagnola and Pellicer's inclusion
  $T_\nu(p_i F(\mathbb{G}) p_i) \subseteq p_{i-1} F(\mathbb{G}) p_{i-1}$, under which Fagnola and
  Pellicer's Proposition 4.1 (`isCyclicPartition_iff_forall_stochasticOperator_eq`), Proposition
  4.2 (`exists_isCyclicPartition_of_isPeriodicWalk`), Theorem 4.4
  (`isGroupLikeProj_zero_of_isCyclicPartition`), and Theorem 4.6
  (`isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset`) hold as used throughout
  Section 4.

### 2. Section 4.3.1 (`main.tex:729-733`): Omitted Imaginary Unit in the Displayed $\widehat{S_3}$ Pure-State Exponents

- **Compiled statement**: For the two-dimensional irreducible unitary representation
  $\rho : S_3 \to \mathrm{GL}(\mathbb{C}^2)$ and unit vector $\xi = (1, \sqrt{2})/\sqrt{3} \in
  \mathbb{C}^2$, `main.tex:732` displays the matrix-coefficient functional
  $u(\sigma) = \langle \xi, \rho(\sigma)\xi \rangle$ on $F(\widehat{S_3}) = \mathbb{C}[S_3]$ as
  $$u = \delta_e + \frac{2\sqrt{2}}{3}\delta_{(12)} - \frac{\sqrt{2}}{3}\delta_{(23)}
    - \frac{\sqrt{2}}{3}\delta_{(13)} + \frac{e^{-5\pi/6}}{\sqrt{3}}\delta_{(123)}
    + \frac{e^{5\pi/6}}{\sqrt{3}}\delta_{(132)}.$$
- **Note**: This formula is the exact matrix-coefficient expansion for the diagonalized complex
  two-dimensional unitary representation $\rho((123)) = \mathrm{diag}(e^{2\pi i/3}, e^{4\pi i/3})$,
  $\rho((12)) = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ with
  $\xi = (1, \sqrt{2})/\sqrt{3}$, except for a missing imaginary unit $i$ in the exponents
  $e^{\mp 5\pi i/6}$. Without $i$, the real coefficients $e^{-5\pi/6}/\sqrt{3}$ and
  $e^{5\pi/6}/\sqrt{3}$ are unequal and fail Hermiticity $\varphi(x^*) = \overline{\varphi(x)}$ on
  $\delta_{(123)}$ (since $(123)^{-1} = (132)$). Restoring $i$ yields complex conjugate
  coefficients $e^{\mp 5\pi i/6}/\sqrt{3} = -\frac{1}{2} \mp \frac{\sqrt{3}}{6} i$ of modulus
  $1/\sqrt{3} < 1$, giving an ergodic pure state on $\widehat{S_3}$.
- **Witness and formalization**: Non-membership of the literal missing-$i$ expression in
  `TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))` is verified in
  `Papers.arxiv_2004_01234.symmThreeV2PrintedPureState_not_mem_stateSpace` (`PureStateWalks.lean`).
  The exact complex-basis vector state with $e^{\mp 5\pi i/6}/\sqrt{3}$ is constructed in
  `Papers.arxiv_2004_01234.symmThreeV2PureState`, with all six basis coefficients verified in
  `symmThreeV2PureState_single_eval`, purity in `symmThreeV2PureState_mem_extremePoints`, and
  ergodicity in `isErgodicWalk_symmThreeV2PureState` (alongside the unitarily equivalent
  real-basis vector state `symmThreeIrrepPureState`).

### 3. Section 5.1 (`main.tex:751`): Single-Factor $B = M_{n_1}(\mathbb{C})$ Sufficiency Claim for Eq. (13)

- **Compiled statement**: Writing $F(\mathbb{G}) \cong (\bigoplus_{i=1}^{m_1} \mathbb{C} e_i)
  \oplus \bigoplus_{i=m_1+1}^N M_{n_i}(\mathbb{C}) =: A_1 \oplus B$ ($n_i > 1$ for $i > m_1$),
  `main.tex:751` asserts that *"where $n_1$ is the number of one-dimensional factors in
  $F(\mathbb{G})$, whenever $B$ consists of a single factor $M_{n_1}(\mathbb{C})$, the relations
  (13) hold, and so the random walk given by a pure state on such a quantum group is never
  ergodic."*
- **Note**: In both the Kac--Paljutkin quantum group $\mathfrak{G}_0$ and the Sekine quantum
  groups $Y_n$ ($F(Y_2) \cong \mathbb{C}[D_4]$), the number of one-dimensional factors is $n^2$
  and $B = M_n(\mathbb{C}) = M_{\sqrt{m_1}}(\mathbb{C})$ (so $\dim A_1 = \dim B$) rather than
  $M_{m_1}(\mathbb{C})$. As stated literally with $B = M_{n_1}(\mathbb{C})$, the claim fails on
  the cocommutative dual quantum group $\widehat{S_3}$ with function algebra
  $F(\widehat{S_3}) = \mathbb{C}[S_3] \cong \mathbb{C} \oplus \mathbb{C} \oplus M_2(\mathbb{C})$:
  here $F(\widehat{S_3})$ has $n_1 = 2$ one-dimensional central projections ($e_{\mathrm{triv}}$
  and $e_{\mathrm{sgn}}$) and a single non-commutative matrix summand
  $B \cong M_2(\mathbb{C}) = M_{n_1}(\mathbb{C})$, yet no $\mathbb{Z}_2$-graded $C^*$-Hopf split
  Eq. (13) exists on $\mathbb{C}[S_3]$, and the two-dimensional irreducible representation pure
  state from Section 4.3.1 (`symmThreeIrrepPureState`, and equivalently `symmThreeV2PureState`)
  **is** ergodic.
- **Witness and formalization**: Verified on `MonoidAlgebra ℂ (Equiv.Perm (Fin 3))` in
  `Papers.arxiv_2004_01234.erratum_single_factor_mn1_symmThree_counterexample`
  (`Z2GradedPureStates.lean`), while the valid $\mathbb{Z}_2$-graded pure-state non-ergodicity
  argument under Eq. (13) is formalized in `IsZ2GradedCStarHopfSplit.not_isErgodicWalk_of_mem_extremePoints`
  and instantiated on $\mathfrak{G}_0$ (`KacPaljutkin.lean`) and Sekine $Y_2$
  (`Z2GradedPureStates.lean`).

### 4. Section 5.3, Proposition 5.2 (`main.tex:811-813`): Proper Subgroup $H < G$ vs. Non-Trivial Subgroup $H \le G$

- **Compiled statement**: Proposition 5.2 (`main.tex:811-813`) states that a random walk
  $u \in M_p(\widehat{G})$ on a finite dual group is ergodic if and only if $u$ does not coincide
  with a character on a non-trivial subgroup $H < G$ (written with strict subgroup containment
  $H < G$).
- **Note**: In Freslon (*Canad. Math. Bull.*, 2020, Proposition 3.1, cited at `main.tex:811`) and
  in the Section 5.3 derivation (`main.tex:819-837`, where proper group-like projections
  $\chi_H \neq \chi_{\{e\}} = \mathds{1}_{\widehat{G}}$ in $\mathbb{C}[G]$ correspond to arbitrary
  non-trivial subgroups $H \le G$ with $H \neq \{e\}$, including $H = G$ when $|G| > 1$), the
  subgroup condition is $H \le G$ with $H \neq \{e\}$ rather than $H < G$. On
  $G = \mathbb{Z}/2\mathbb{Z}$ (`Multiplicative (ZMod 2)`), there is no subgroup satisfying
  $\{e\} < H < G$, yet the non-trivial sign character ($0 \mapsto 1$, $1 \mapsto -1$) defines a
  state in $M_p(\widehat{\mathbb{Z}/2\mathbb{Z}})$ whose random walk has period $2$ and is not
  ergodic.
- **Witness and formalization**: Verified on `MonoidAlgebra ℂ (Multiplicative (ZMod 2))` in
  `Papers.arxiv_2004_01234.erratum_freslon_proper_subgroup_counterexample` (`DualErgodic.lean`),
  and proved for non-trivial subgroups $H \le G$ ($H \neq \perp$) in
  `Papers.arxiv_2004_01234.freslon_dual_ergodic_theorem`,
  `Papers.arxiv_2004_01234.freslon_dual_ergodic_theorem_posDefFunctional`, and
  `Papers.arxiv_2004_01234.freslon_dual_ergodic_theorem_circle` (`DualErgodic.lean`).

### 5. Section 5.4, Eq. (14) (`main.tex:844-846`): Omitted Matrix Trace in the Plancherel $L^2$ Expansion

- **Compiled statement**: Eq. (14) (`main.tex:844-846`) displays the Plancherel $L^2$-norm
  squared expansion as
  $$\|\nu^{\star k} - \pi\|_2^2 = \sum_{\alpha \in \operatorname{Irr}(\mathbb{G}) \setminus \{\tau\}}
    d_\alpha \left[\left(\widehat{\nu}(\alpha)^*\right)^k \widehat{\nu}(\alpha)^k\right].$$
- **Note**: For each irreducible representation $\kappa_\alpha$ of dimension $d_\alpha$, the
  product $(\widehat{\nu}(\alpha)^*)^k \widehat{\nu}(\alpha)^k$ is a $d_\alpha \times d_\alpha$
  matrix rather than a scalar, so the scalar $L^2$-norm squared requires taking its matrix trace
  $\operatorname{Tr}\!\left[(\widehat{\nu}(\alpha)^*)^k \widehat{\nu}(\alpha)^k\right]$.
  Indeed, `main.tex:869-871` implicitly applies $\operatorname{Tr}(I_{d_\alpha}) = d_\alpha$ when
  specializing Eq. (14) to central states to obtain
  $\sum_{\alpha \neq \tau} d_\alpha^2 |f_\alpha / d_\alpha|^{2k}$.
- **Formalization**: `Papers.arxiv_2004_01234.l2NormSq_convPow_sub_haarState` and
  `Papers.arxiv_2004_01234.distanceToRandom_sq_le_sum_fourierTransform` (`CentralErgodic.lean`)
  include the explicit `Matrix.trace` factor, from which the central-state specialization
  (`l2NormSq_convPow_sub_haarState_of_central`) and Corollary 5.3 (`baraquin_ergodic_theorem`,
  `baraquin_ergodic_theorem_centralAlgebra`) follow directly.

## Mathematical Carriers

Finite quantum groups are modeled via their algebras of functions as finite-dimensional unital
complex $C^*$-Hopf algebras `A` (`[CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
[FiniteDimensional ℂ A]`), built on reusable foundations in
`PaperLib.Analysis.CStarAlgebra.MarkovErgodic.{SupportProjection,SchwarzSpectrum,HereditaryIrreducible,CyclicPartition}`
and
`PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.{Basic,HaarDensity,IdempotentState,Plancherel,GroupFunction,GroupRealizations}`:

- **General finite quantum groups**: `CStarHopfAlgebra A`, unique faithful tracial Haar state
  `CStarHopfAlgebra.haarState A`, central Haar projection `CStarHopfAlgebra.haarProjection A`,
  counit state `CStarHopfAlgebra.counitState A`, state convolution `WeakDual.conv`, Riesz density
  `WeakDual.rieszDensity`, Van Daele density convolution `CStarHopfAlgebra.densityConv`, Markov
  slice `CStarHopfAlgebra.markovSlice`, and finite quantum group dual `CStarHopfAlgebra.Dual A`.
- **Classical, dual group, and non-commutative quantum group realizations**:
  `GroupFunctionAlgebra G` ($C(G)$), `MonoidAlgebra ℂ G` ($F(\widehat{G}) = \mathbb{C}[G]$), and
  `KacPaljutkinAlg` ($F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$), with concrete
  non-commutative witnesses on `Equiv.Perm (Fin 3)` ($S_3$), `DihedralGroup 4`
  ($Y_2 = \mathbb{C}[D_4]$), and the 8-dimensional Kac--Paljutkin quantum group $\mathfrak{G}_0$
  (where the Hadamard unitary on the $M_2(\mathbb{C})$ block identifies `kacPaljutkinP6` and
  `kacPaljutkinP7` with $\eta + e_4 + E_{11}$ and $\eta + e_4 + E_{22}$ at `main.tex:388-389`).

## Module Map

| Module | Paper sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2004_01234/Defs.lean` | §1.1–§1.4, §2.1 | Haar projection dichotomy, state support projection `stateSupportProj`, `IsErgodicWalk`, Proposition 2.1 (`stochasticOperator_properties`, `stochasticOperatorCP`), plus supporting extensions (`vanDaele_convolution_theorem`, $L^1$ total-variation identity, `distanceToRandom` and `quantumSeparationDistance` monotonicity). |
| `Papers/arxiv_2004_01234/SpectralAndDuals.lean` | §1.5, §2.2 | Group algebra $\mathbb{C}[G]$ basis Hopf structure, subgroup projections $\chi_H$, positive-definite states and GNS unitary representations (`exists_unitary_gns_of_mem_stateSpace`), dual ergodicity criterion, Proposition 2.2 (`peripheralSpectrumMulEquiv`, `stochasticOperator_spectrum_and_cyclic_peripheral`), plus $L^2(\pi)$-symmetry and spectral convergence-rate extensions. |
| `Papers/arxiv_2004_01234/Irreducibility.lean` | §3.1–§3.3 | `IsReducibleWalk` / `IsIrreducibleWalk`, `IsQuantumSubgroupHom`, Franz–Skalski idempotent-state and five-way subgroup equivalences (`quantumSubgroup_tfae_of_isGroupLikeProj`), non-normal quasi-subgroup on $\mathbb{C}[S_3]$, Fagnola–Pellicer subharmonic irreducibility (`isFagnolaPellicerIrreducible_iff_isIrreducibleWalk`), quantum Cayley bound (Corollary 3.11), and Theorem 3.13 (`isIrreducibleWalk_iff_not_supportedOnProperQuasiSubgroup`). |
| `Papers/arxiv_2004_01234/KacPaljutkinAlg.lean` | §3.1.2, §5.1 | Explicit construction of the 8-dimensional Kac--Paljutkin $*$-algebra $F(\mathfrak{G}_0) = \mathbb{C}^4 \oplus M_2(\mathbb{C})$ (`KacPaljutkinAlg`), Klein-4 Pauli automorphisms `kpAut`, and Bell coproduct projections `kpBell`. |
| `Papers/arxiv_2004_01234/KacPaljutkinHopf.lean` | §3.1.2, §5.1 | Kac--Paljutkin coproduct `kpComul`, counit `kpCounit`, transpose antipode `kpAntipode`, faithful $*$-representation, `CStarAlgebra`, and `CStarHopfAlgebra` instance on `KacPaljutkinAlg`. |
| `Papers/arxiv_2004_01234/KacPaljutkin.lean` | §3.1.2, §5.1 | Haar state and Haar projection $\eta$ on $\mathfrak{G}_0$, Pal's non-subgroup group-like projections `kacPaljutkinP6` and `kacPaljutkinP7`, subgroup maximality above $\phi_6$ (`kacPaljutkin_only_whole_subgroup_above_p6`), genuine non-cocommutativity and $\mathbb{C}[D_4]$ separation witnesses, and $\mathbb{Z}_2$-graded pure-state non-ergodicity (`not_isErgodicWalk_of_mem_extremePoints_kacPaljutkin`). |
| `Papers/arxiv_2004_01234/Periodicity.lean` | §4.1–§4.2 | `IsCyclicPartition`, `IsPeriodicWalk`, `walkPeriod`, Definition 4.1 corner-equality counterexample on $\mathbb{Z}/4\mathbb{Z}$, Proposition 4.2, Proposition 4.3, Theorem 4.4 (`isGroupLikeProj_zero_of_isCyclicPartition`), periodic $\mathbb{C}[S_3]$ walk, Main Theorem 4.6 (`isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset`), and Corollary 4.7 (`isErgodicWalk_of_isFaithful`). |
| `Papers/arxiv_2004_01234/PureStateWalks.lean` | §4.3.1 | Wang's coset $*$-subalgebras (`leftCosetSubalgebra`, `rightCosetSubalgebra`) and `IsNormalQuantumSubgroupHom`, missing-$i$ typo check (`symmThreeV2PrintedPureState_not_mem_stateSpace`), complex-basis pure-state ergodic walk `symmThreeV2PureState` matching `main.tex:732` (with $i$ restored), real-basis witness `symmThreeIrrepPureState`, and classical support monotonicity. |
| `Papers/arxiv_2004_01234/Z2GradedPureStates.lean` | §5.1 | `IsZ2GradedCStarHopfSplit`, Eq. (13) subspace-inclusion characterization, $\mathbb{C}[S_3]$ counterexample (`erratum_single_factor_mn1_symmThree_counterexample`), parity alternation and non-ergodicity of all pure states (`not_isErgodicWalk_of_mem_extremePoints`), and non-commutative Sekine $Y_2$ realization on $\mathbb{C}[D_4]$. |
| `Papers/arxiv_2004_01234/CentralErgodic.lean` | §5.2, §5.4 | Theorem 5.1 Zhang convergence (`exists_tendsto_convPow_of_haarProjection_pos`), Eq. (14) Plancherel $L^2$ expansion (with explicit `Matrix.trace`) and Diaconis–Shahshahani upper bound, central-state scalar Fourier transforms, Corollary 5.3 Baraquin's ergodic theorem (`baraquin_ergodic_theorem`), and $\mathbb{C}[S_3]$ witness. |
| `Papers/arxiv_2004_01234/DualErgodic.lean` | Intro, §4.3, §5.3 | Classical subset total-variation formula, cyclic quotient homomorphism (`cyclicPartition_quotientHom_of_groupFunctionAlgebra`), Theorem 0.1 (`isErgodicWalk_groupFunctionAlgebra_iff`), Proposition 5.2 $\mathbb{Z}/2\mathbb{Z}$ proper-subgroup counterexample, Freslon's dual ergodic theorem (`freslon_dual_ergodic_theorem`), and Steinberg's quotient-representation coset extension. |
