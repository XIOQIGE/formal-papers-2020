# Wavelet Sets and Generalized Scaling Sets on Vilenkin Group

Lean 4 formalization of Prasadini Mahapatra, Arpit Chandan Swain, and Divya Singh, *Wavelet Sets and Generalized Scaling Sets on Vilenkin Group* (`arXiv:2008.06185v1`, https://arxiv.org/abs/2008.06185).

## Scope & Summary

Every definition, lemma, theorem, example, remark, and concrete witness in the compiled LaTeX source (`main.tex`, `arXiv:2008.06185v1`) is formalized in `namespace Papers.arxiv_2008_06185` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axioms or unproved assumptions. Statement clarifications and typographical repairs in `main.tex` (Definition 2.3, Lemma 4.1, Example 4.4, Theorem 4.6(iv), and Theorem 4.7) are documented in [Formalization Notes](#formalization-notes).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2008_06185`) | Module |
| :--- | :--- | :--- |
| §2.1 Locally compact Vilenkin group $G, G^*$, subgroups $U_l, U, H, H^\perp$, dilation $A, B$, evaluation $\lambda$, elements $h_{[\alpha]}, \omega_{[\alpha]}, \delta_l$, cylinders $U_{n,\alpha}$ (`137-220`) | `LcVilenkinGroup`, `nhdSubgroup`, `unitSubgroup`, `discreteSubgroup`, `projU`, `projH`, `shiftAut`, `dilate`, `hElem`, `deltaElem`, `natLambda`, `vilenkinLambda`, `cylinderCoset` | `VilenkinGroup.lean` |
| §2.1 Haar measure $\mu$ ($\mu(U)=1$), dilation scaling $\mu(B^n E) = p^n \mu(E)$, character pairing $\chi(x,\omega)$, annihilator $H^\perp$, Walsh systems $W_\alpha, W_\alpha^*$ (`155-210`) | `lcVilenkinHaar`, `lcVilenkinHaar_unitSubgroup`, `lcVilenkinHaar_image_dilate`, `vilenkinPairing`, `mem_discreteSubgroup_iff_forall_vilenkinPairing_eq_one`, `walshG`, `walshDual`, `walshHilbertBasis` | `HaarWalsh.lean` |
| Plancherel unitary equivalence on $L^2(G)$ and $H^\perp$-translation congruence characterization (`165`, `398`, `557`) | `plancherelEquiv`, `vilenkinFourier`, `IsTranslationCongruent`, `isTranslationCongruent_unitSubgroup_iff_bijOn_projU` | `Plancherel.lean` |
| Definition 2.1: Refinable function $\phi \in L_c^2(G)$ and mask $m(\omega)$ (`239-248`) | `refinementMask`, `IsRefinableFun`, `IsCompactlySupportedRefinable`, `IsRefinableL2` | `RefinableMRA.lean` |
| Theorem 2.2: Properties of refinable functions ($\sum a_\alpha = 1$, $\mathrm{supp}\,\phi \subset U_{1-n}$, infinite product, Strang–Fix, partition of unity) (`260-272`) | `refinable_sum_coeff_eq_one`, `refinable_support_subset`, `refinable_hasProd_fourier`, `refinable_strang_fix`, `refinable_partition_of_unity` | `RefinableMRA.lean` |
| Definition 2.3: Blocked sets and transition operator $T_p M$ (`278-287`, see [Formalization Notes](#formalization-notes)) | `tpOperator`, `IsBlockedSet`, `tpOperatorPrinted`, `IsBlockedSetPrinted`, `exists_isBlockedSet_and_not_isBlockedSetPrinted` | `RefinableMRA.lean` |
| Definition 2.4: Multiresolution analysis (MRA) and scaling functions (`300-316`) | `scalingAtom`, `mraSubspace`, `IsVilenkinMRA`, `GeneratesVilenkinMRA` | `MultiresolutionDefs.lean` |
| Theorem 2.5 (Behera–Jahan): Frequency characterization of MRA scaling functions (`324-331`) | `generatesVilenkinMRA_iff_fourier`, `exists_isVilenkinMRA_iff_fourier` | `Multiresolution.lean` |
| Theorem 2.6 (Farkov): Equivalence of MRA generation, modified Cohen's condition, and absence of blocked sets (`350-359`) | `SatisfiesModifiedCohen`, `satisfiesModifiedCohen_iff_not_exists_isBlockedSet`, `generatesVilenkinMRA_iff_not_exists_isBlockedSet`, `generatesVilenkinMRA_iff_satisfiesModifiedCohen`, `haar_mra_witness` | `MultiresolutionDefs.lean`, `FarkovMRA.lean` |
| Definition 3.1: Wavelet sets and $H$-translation congruence (`391-398`) | `waveletAtom`, `IsVilenkinWavelet`, `IsWaveletSet`, `IsVilenkinMultiwavelet`, `IsMultiwaveletSet`, `IsAeTranslationCongruent` | `WaveletSets.lean` |
| Theorem 3.2: Measure-one equivalence for $H^\perp$-tiling sets (`404-430`) | `ae_disjoint_translates_iff_measure_eq_one` | `WaveletSets.lean` |
| Theorem 3.3: Characterization of single wavelet sets (`453-457`) | `isWaveletSet_iff` | `WaveletSets.lean` |
| Theorem 3.4: Characterization of multiwavelet sets and coset witness (`468-472`) | `isMultiwaveletSet_iff`, `isMultiwaveletSet_coset` | `WaveletSets.lean` |
| §4 Maps $\rho : G^* \to U^*$ and $I : U^* \to U^*$, and Lemma 4.1 (`557-594`, see [Formalization Notes](#formalization-notes)) | `mapI`, `iterate_mapI_eq_projU_dilate`, `mapI_eq_mapI_iff`, `mapI_eq_mapI_iff_literal_of_notMem_or_mem`, `exists_counterexample_lemma4_1_unswapped` | `GeneralizedScalingSets.lean` |
| Theorem 4.2: Translation congruence of $B^{n+1}\Upsilon_n$ (`606-660`) | `upsilonSeq`, `isTranslationCongruent_dilate_upsilonSeq`, `isTranslationCongruent_dilate_upsilonSeq_nhdSubgroup_one` | `GeneralizedScalingSets.lean` |
| Definition 4.3 & Example 4.4: Generalized scaling sets (`669-681`, see [Formalization Notes](#formalization-notes)) | `IsGeneralizedScalingSet`, `singleWaveletSet`, `isWaveletSet_singleWaveletSet`, `exampleScalingSet`, `isGeneralizedScalingSet_example` | `GeneralizedScalingSets.lean` |
| Lemma 4.5: Wavelet-set union characterization (`693-715`) | `isGeneralizedScalingSet_iff_exists_isWaveletSet` | `GeneralizedScalingSets.lean` |
| §4 Remark: Consistency equation for generalized scaling sets (`729-736`) | `periodizedIndicator`, `periodizedIndicator_dilate_neg_one_of_isGeneralizedScalingSet` | `GeneralizedScalingSets.lean` |
| Theorem 4.6: Four-condition characterization of generalized scaling sets (`745-807`, see [Formalization Notes](#formalization-notes)) | `isGeneralizedScalingSet_iff` | `GeneralizedScalingSets.lean` |
| Theorem 4.7: Sufficient condition for $BS \setminus S$ to be a wavelet set (`823-846`, see [Formalization Notes](#formalization-notes)) | `isWaveletSet_diff_of_nhds_zero`, `isGeneralizedScalingSet_of_nhds_zero` | `GeneralizedScalingSets.lean` |

## Module Layout

- `Papers/arxiv_2008_06185/CompactVilenkin.lean` — Self-contained compact Vilenkin group $G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}/m_k\mathbb{Z}$, normalized product Haar measure, clopen cylinders, Vilenkin/Walsh Hilbert basis completeness in $L^2(G_m)$, and radix-scale partial-sum averages.
- `Papers/arxiv_2008_06185/VilenkinGroup.lean` — Locally compact Vilenkin group $G$ and dual $G^*$, subgroups $U_l, U, H, H^\perp$, dilations $A^n, B^n$, projections $\rho, l$, evaluation $\lambda$, and radix cosets $U_{n,\alpha}$.
- `Papers/arxiv_2008_06185/HaarWalsh.lean` — Product-discrete topology, Haar measure $\mu$ ($\mu(U) = 1$), dilation scaling $\mu(B^n E) = p^n\mu(E)$, character pairing $\chi(x,\omega)$, annihilator $H^\perp$, and generalized Walsh systems $W_\alpha, W_\alpha^*$.
- `Papers/arxiv_2008_06185/Plancherel.lean` — Plancherel unitary equivalence on $L^2(G)$, Fourier transform on $L_c^2(G)$, translation/dilation modulation identities, and exact $H^\perp$-translation congruence.
- `Papers/arxiv_2008_06185/RefinableMRA.lean` — Refinement masks, compactly supported refinable functions (Definition 2.1), Theorem 2.2, blocked sets (Definition 2.3), and the Definition 2.3 printed-operator separation witness.
- `Papers/arxiv_2008_06185/MultiresolutionDefs.lean` — Multiresolution analyses (Definition 2.4), scaling subspaces $V_j$, modified Cohen's condition, and equivalence `(b) ↔ (c)` of Theorem 2.6.
- `Papers/arxiv_2008_06185/Multiresolution.lean` — Frequency characterization of MRA scaling functions (Theorem 2.5).
- `Papers/arxiv_2008_06185/FarkovMRA.lean` — Farkov MRA characterization for compactly supported refinable functions (Theorem 2.6) and the Haar MRA witness.
- `Papers/arxiv_2008_06185/WaveletSets.lean` — Wavelet sets, multiwavelet sets (Definition 3.1), Theorem 3.2, Theorem 3.3, Theorem 3.4, and the coset multiwavelet set witness.
- `Papers/arxiv_2008_06185/GeneralizedScalingSets.lean` — Maps $\rho$ and $I$, Lemma 4.1 (and unswapped-order separation witness), Theorem 4.2, Definition 4.3, Example 4.4, Lemma 4.5, Remark, Theorem 4.6, and Theorem 4.7.

## Source & Attribution

- **Title**: *Wavelet Sets and Generalized Scaling Sets on Vilenkin Group*
- **Author(s)**: Prasadini Mahapatra, Arpit Chandan Swain, Divya Singh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2008.06185 (`arXiv:2008.06185v1`); arXiv math.FA (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records the typographical repairs and clarified hypotheses between the compiled LaTeX source (`main.tex`, `arXiv:2008.06185v1`) and the Lean 4 formalization.

### 1. Definition 2.3 (`main.tex:278-287`) — Transition Operator $T_p M$ and Nonemptiness for Blocked Sets

- **Source location:** `main.tex:278-287` (`arXiv:2008.06185v1`, Definition 2.3).
- **Clarification & repair:** In the definition of a blocked set $M \subset U^*$ for a refinement mask $m$, the transition operator $T_p M$ is printed with exponent $-l$ on $B$:
  $$T_p M = \bigcup_{l=0}^{p-1} \{B^{-l}\omega_{[l]} + B^{-1}(\omega) : \omega \in M\}.$$
  In Farkov (*Multiresolution analysis and wavelets on Vilenkin Groups*, Facta Univ. 21 (2008), 309–325, Definition 2), the translation term is $\delta_l = B^{-1}\omega_{[l]}$, i.e.,
  $$T_p M = \bigcup_{l=0}^{p-1} \{\delta_l + B^{-1}(\omega) : \omega \in M\},$$
  and the finite union of cylinder cosets $M = \bigcup_{s \in S} U^*_{n-1, s}$ is implicitly nonempty (`S.Nonempty`).
- **Separation witness (`Papers/arxiv_2008_06185/RefinableMRA.lean`):** For $p = 3$ and $n = 2$, let $M = U^*_{1,1}$ (`cylinderCoset 3 1 1`). Taking $l = 2$ and $\omega = B^{-1}\omega_{[1]} \in M$, the literally printed formula produces
  $$B^{-2}\omega_{[2]} + B^{-1}(B^{-1}\omega_{[1]}) = B^{-2}(\omega_{[2]} + \omega_{[1]}) = 0 \in U^*_{1,0},$$
  because $\omega_{[2]} + \omega_{[1]} = 0$ in $H^\perp \subset G^*$ for $p = 3$. Hence $M = U^*_{1,1}$ is never blocked under the literally printed operator whenever $m(0) \neq 0$, whereas it is blocked under Farkov's operator for the explicit mask
  $$m(\omega) = \frac{1 - W_1^*(\delta_1)\overline{W_3^*(\omega)}}{1 - W_1^*(\delta_1)}$$
  (which satisfies $m(0) = 1$).
  - Formalized in `Papers.arxiv_2008_06185.exists_isBlockedSet_and_not_isBlockedSetPrinted` (via `not_isBlockedSetPrinted_cylinderCoset_of_mask_zero_ne_zero` and `isBlockedSet_printedOpCounterexample`).
- **Formalized statement:** Using `Papers.arxiv_2008_06185.tpOperator` ($\delta_l + B^{-1}\omega$) and `S.Nonempty` in `Papers.arxiv_2008_06185.IsBlockedSet` restores the full equivalence of Theorem 2.6 (`satisfiesModifiedCohen_iff_not_exists_isBlockedSet`, `generatesVilenkinMRA_iff_not_exists_isBlockedSet`, and `generatesVilenkinMRA_iff_satisfiesModifiedCohen`).

### 2. Lemma 4.1 (`main.tex:585-590`) — Symmetry of Fiber Cases for $I(\omega_1) = I(\omega_2)$

- **Source location:** `main.tex:585-590` (`arXiv:2008.06185v1`, Lemma 4.1).
- **Clarification & repair:** In the characterization of $I(\omega_1) = I(\omega_2)$ for $\omega_1, \omega_2 \in U^*$, condition (i) (`main.tex:587`) states only the asymmetric orientation
  $$\omega_1 \in U^* \setminus U_1^*, \quad \omega_2 \in U_1^*, \quad \text{and} \quad \omega_1 \ominus \omega_2 = 0.\sigma \quad (\sigma = (\omega_1)_1),$$
  omitting the symmetric branch where $\omega_1 \in U_1^*$ and $\omega_2 \in U^* \setminus U_1^*$.
- **Witness (`Papers/arxiv_2008_06185/GeneralizedScalingSets.lean`):** For any $p \ge 2$, taking $\omega_1 = 0 \in U_1^*$ and $\omega_2 = \delta_1 \in U^* \setminus U_1^*$ gives $I(\omega_1) = 0 = I(\omega_2)$, while none of conditions (i)–(iii) holds in the unswapped order (`Papers.arxiv_2008_06185.exists_counterexample_lemma4_1_unswapped`).
- **Formalized statement:** Including both orientations of the mixed-membership case yields the unconditional equivalence `Papers.arxiv_2008_06185.mapI_eq_mapI_iff` for all $\omega_1, \omega_2 \in U^*$ (and `mapI_eq_mapI_iff_literal_of_notMem_or_mem` recovers the literal three-clause statement under $\omega_1 \notin U_1^* \lor \omega_2 \in U_1^*$).

### 3. Example 4.4 (`main.tex:679-681`) — Referenced Single Wavelet Set

- **Source location:** `main.tex:679-681` (citing commented-out Example 3.5 at `main.tex:487-502`).
- **Clarification:** Example 4.4 defines $S = \bigcup_{j=1}^\infty B^{-j}\Omega$ for the single wavelet set $\Omega$ of Example 3.5, whose LaTeX block is commented out in `main.tex:487-502`. The formalization reconstructs that single wavelet set for $r = 1$ (valid for all $p \ge 2$) as `Papers.arxiv_2008_06185.singleWaveletSet` (`isWaveletSet_singleWaveletSet`) and verifies that `exampleScalingSet` is a generalized scaling set (`isGeneralizedScalingSet_example`).

### 4. Theorem 4.6(iv) (`main.tex:751`) — Addition Symbol in the Consistency Equation

- **Source location:** `main.tex:751` (`arXiv:2008.06185v1`, Theorem 4.6(iv)).
- **Clarification:** Condition (iv) prints $\eta(B\omega) \oplus 1$ on the right-hand side (`main.tex:751`, `785`), where $\oplus$ elsewhere denotes group addition in $G^*$. Because $\eta(\omega) = \sum_{h \in H^\perp} \mathbf{1}_S(\omega \oplus h)$ is scalar-valued, `Papers.arxiv_2008_06185.isGeneralizedScalingSet_iff` formalizes the right-hand side with standard addition `periodizedIndicator p S (dilate p 1 ω) + 1`, matching the manuscript's own derivation at `main.tex:780-784`.

### 5. Theorem 4.7 (`main.tex:823-829`) — Finite-Measure Hypothesis

- **Source location:** `main.tex:823-829` (`arXiv:2008.06185v1`, Theorem 4.7).
- **Clarification & repair:** The formalization (`Papers.arxiv_2008_06185.isWaveletSet_diff_of_nhds_zero` and `Papers.arxiv_2008_06185.isGeneralizedScalingSet_of_nhds_zero`) adds the explicit finite-measure hypothesis `hfin : lcVilenkinHaar p hp S ≠ ∞`.
- **Mathematical rationale:** Working in $\mathbb{R}_{\ge 0} \cup \{\infty\}$, without a finiteness guard the full group $S = G^*$ is measurable, contains a neighborhood of $0$, is $B^{-1}$-invariant, and satisfies
  $$1 + \sum_{h \in H^\perp} \mathbf{1}_{G^*}(\omega \oplus h) = 1 + \infty = \infty = \sum_{h \in H^\perp} \mathbf{1}_{G^*}(B^{-1}(\omega \oplus h))$$
  everywhere, while $BS \setminus S = \emptyset$ is not a wavelet set. Under the remaining hypotheses, $\mu^*(S) < \infty$ is equivalent to almost-everywhere finiteness of $\eta_S(\omega) = \sum_{h \in H^\perp} \mathbf{1}_S(\omega \oplus h)$ (since $\int_{U^*} \eta_S\, d\mu^* = \mu^*(S)$), which is implicitly used in the subtraction step at `main.tex:836`.
