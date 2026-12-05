# On linear shifts of finite type and their endomorphisms

Lean 4 formalization of Tullio Ceccherini-Silberstein, Michel Coornaert, and Xuan Kien Phung,
*On linear shifts of finite type and their endomorphisms* (`arXiv:2011.14191`).

## Formalization Notes

Source audited: `main.tex` (`arXiv:2011.14191`, source preprint dated September 12, 2021 in
`main.tex`).

Two statements in Subsection 7.3 (lines 1910–1951 of `main.tex`) require refinement over infinite
groups or infinite-dimensional spaces whose distinguished sequence `{e_n}` does not span the whole
alphabet. Each discrepancy is established below by a compiling Lean counterexample on concrete
mathematical objects satisfying the paper's standing hypotheses, together with its sharp repaired
characterization in [`Examples.lean`](Papers/arxiv_2011_14191/Examples.lean).

### 1. Pointwise nilpotency of product linear cellular automata over infinite groups

- **Source location**: `main.tex`, Subsection 7.3, line 1922:
  > "Note that $f$ is nilpotent (resp.\ pointwise nilpotent) if and only if $\tau_f$ is nilpotent
  > (resp.\ pointwise nilpotent)."
  and Example (2), line 1937:
  > "However, $f$ and therefore $\tau_f$ are pointwise nilpotent."
- **Note**: For any group $G$ and linear endomorphism $f \colon A \to A$, the
  product linear cellular automaton $\tau_f = \prod_{g \in G} f$ satisfies
  $\tau_f$ nilpotent $\iff$ $f$ nilpotent (`isNilpotentMap_prodLinearCA_iff`), and when $G$ is
  **finite**, $\tau_f$ is pointwise nilpotent $\iff$ $f$ is pointwise nilpotent
  (`isPointwiseNilpotent_prodLinearCA_iff_of_finite`). However, when $G$ is **infinite** and $f$ is
  pointwise nilpotent without being globally nilpotent (such as the shift-down map $e_0 \mapsto 0$,
  $e_{n+1} \mapsto e_n$ in Example (2)), for each $k \in \mathbb{N}$ there exists $a_k \in A$ with
  $f^{k+1}(a_k) \neq 0$; placing $a_k$ at distinct coordinates $\iota(k) \in G$ produces a single
  configuration $x \in A^G$ that is never annihilated by any finite iterate $\tau_f^n(x)$. Thus,
  over any infinite group $G$, $\tau_f$ is pointwise nilpotent if and only if $f$ is **globally**
  nilpotent.
- **Lean counterexample**:
  `Papers.arxiv_2011_14191.erratum_pointwiseNilpotent_prodLinearCA_infinite_group` in
  [`Examples.lean`](Papers/arxiv_2011_14191/Examples.lean), constructed on $G = \mathbb{Z}$
  (`Multiplicative ℤ`) and $A = \mathbb{N} \to_0 \mathbb{Q}$ (`ℕ →₀ ℚ`) with
  $f = \mathrm{shiftDownLinearMap}$, proving that $f$ is pointwise nilpotent while
  `prodLinearCA (Multiplicative ℤ) f` is not pointwise nilpotent.
- **Amended theorems**:
  - Finite groups: `isPointwiseNilpotent_prodLinearCA_iff_of_finite` and
    `isPointwiseNilpotent_prodLinearCA_shiftDownLinearMap_of_finite`.
  - Infinite groups: `isPointwiseNilpotent_prodLinearCA_iff_of_infinite`,
    `not_isPointwiseNilpotent_prodLinearCA_of_infinite_of_not_isNilpotentMap`, and
    `not_isPointwiseNilpotent_prodLinearCA_shiftDownLinearMap_of_infinite`.

### 2. Surjectivity and limit set in Example (2) with a nontrivial complement $A_2$

- **Source location**: `main.tex`, Subsection 7.3,
  lines 1924–1926 and Example (2), lines 1935–1937:
  > "Suppose that $A$ is infinite-dimensional. Let $\{e_n: n \in \N\} \subset A$ be an independent
  > subset and set $A_1 \coloneqq \mathrm{span}_K\{e_n: n \in \N\}$ and $A_2 \coloneqq A \ominus A_1$. ...
  > Consider the linear map $f \colon A \to A$ defined by setting $f(e_0) = 0$, $f(e_n) = e_{n-1}$
  > for all $n \geq 1$, and $f(a) = 0$ for all $a \in A_2$. Then $f$ and therefore $\tau_f$ are
  > surjective so that $\tau_f$ is not nilpotent, $\Omega(\tau_f) = A^G$."
- **Note**: Because $f(A_1) = A_1$ and $f|_{A_2} = 0$, the image and limit set
  satisfy $\mathrm{im}(f) = \Omega(f) = A_1$ and $\Omega(\tau_f) = A_1^G$. Whenever $A_2 \neq \{0\}$
  (for instance when $A$ has uncountable dimension or $\{e_n\}_{n \in \mathbb{N}}$ omits a basis
  element), neither $f$ nor $\tau_f$ is surjective and $\Omega(\tau_f) = A_1^G \subsetneq A^G$.
  Surjectivity of $f$ and $\tau_f$ and equality $\Omega(\tau_f) = A^G$ hold if and only if
  $A_2 = \{0\}$ (i.e., $\{e_n\}_{n \in \mathbb{N}}$ is a countable basis of $A$).
- **Lean counterexample**:
  `Papers.arxiv_2011_14191.erratum_example2_not_surjective_of_nontrivial_complement` in
  [`Examples.lean`](Papers/arxiv_2011_14191/Examples.lean), constructed on
  $A = (\mathbb{N} \to_0 \mathbb{Q}) \times \mathbb{Q}$ with $e_n = (\delta_n, 0)$ and nontrivial
  complement $A_2 = \{0\} \times \mathbb{Q} \neq \bot$, proving $\neg\,\mathrm{Surjective}(f)$,
  $\neg\,\mathrm{Surjective}(\tau_f)$, and $\Omega(\tau_f) \neq A^G$.
- **Amended theorems**:
  - Arbitrary infinite-dimensional $A$ and complement $A = A_1 \oplus A_2$:
    `exists_shiftDown_linearMap_of_not_finiteDimensional`, establishing $\Omega(f) = A_1$ and
    $\Omega(\tau_f) = A_1^G$ (alongside pointwise nilpotency and non-nilpotency of $f$).
  - Countable-basis case ($A_2 = \bot$): `shiftDownLinearMap`, `surjective_shiftDownLinearMap`,
    `surjective_prodLinearCA_shiftDownLinearMap`, and `limitSet_prodLinearCA_shiftDownLinearMap`.

## Source & Attribution

- **Title**: *On linear shifts of finite type and their endomorphisms*
- **Authors**: Tullio Ceccherini-Silberstein, Michel Coornaert, Xuan Kien Phung
- **Source**: [arXiv:2011.14191](https://arxiv.org/abs/2011.14191) (submitted November 28, 2020; source preprint revised September 12, 2021 in `main.tex`); published in *Journal of Pure and Applied Algebra* 226 (2022), no. 6, Paper No. 106962, 27 pp, DOI [`10.1016/j.jpaa.2021.106962`](https://doi.org/10.1016/j.jpaa.2021.106962)
- **Source License / Dedication**: CC0 1.0 Universal (`CC0 1.0`) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), [legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)). Under CC0 1.0, the authors waived copyright and related rights in the source preprint; standard attribution and provenance are retained here.
- **Warranty Disclaimer**: This formalization is provided on an "as-is" basis without warranties of any kind (cf. Section 4 of the CC0 1.0 legal code).
- **Modification / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2011_14191/*.lean`) and companion documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from `main.tex`.
- **Non-Endorsement Notice**: The original authors and publisher are not affiliated with and do not endorse this formalization.

## Scope

All formalized results compile `sorry`-free in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Covered material**: Every definition, theorem, proposition, lemma, corollary, and Section 7 example in Sections 1–7 of `main.tex`, including the Linear Garden of Eden theorem of Ceccherini-Silberstein and Coornaert (2012) used in Section 5 for Corollary 1.7, Philip Hall's theorem for group rings of polycyclic-by-finite groups used for Corollary 1.4, and the full recurrence hierarchy (`Per ⊆ Rec ⊆ NW ⊆ CR ⊆ Ω`) used in Theorem 1.5.
- **Informal remarks and boundary notes**:
  - In Section 6, brief prose remarks cite external results of Bartholdi and Kropholler–Lorensen (amenability of groups with one-sided Noetherian group rings) and Olshanskii's Tarski monsters as an open example; these are informal commentary outside the numbered theorem environments and are not formalized.
  - On line 404 of `main.tex`, the definition of strong irreducibility writes $x, y \in A^G$ for the input configurations rather than $x, y \in \Sigma$; `Papers.arxiv_2011_14191.IsStronglyIrreducible` follows the standard definition $x, y \in \Sigma$ from Ceccherini-Silberstein and Coornaert (2012), as required by Corollary 1.7 (for instance when $\tau = 0$ and $\Omega(\tau) = \{0\}$).
  - For Remark 6.6, `isLinearMarkovType_of_isPolycyclic_inductive` and `isLinearMarkovType_of_isVirtuallyPolycyclic_inductive` establish Corollary 1.4 inductively along a polycyclic series using Lemma 6.2 and Lemma 6.3, where Lemma 6.3 (`isLinearMarkovType_of_normal_isCyclic_quotient`) is proved via Theorem 1.3 and the cyclic-quotient group-ring Hilbert basis step (`MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient`) rather than the purely symbolic-dynamics argument of Lemma 6.3 in the paper.
  - Two statement discrepancies in Subsection 7.3 (pointwise nilpotency of product linear cellular automata over infinite groups, and surjectivity / limit-set equality in Example (2) when the complement $A_2$ is nontrivial) are disproved by concrete Lean counterexamples and replaced by sharp amended theorems; see `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2011_14191/Basic.lean`](Papers/arxiv_2011_14191/Basic.lean): shift action, prodiscrete uniformity, `LinearSubshift`, linear SFTs, `IsLinearCA`, `LinearCA`, `IsLinearCAOn`, `IsLinearSofic`, `IsPreInjectiveOn`, `IsStronglyIrreducible`, and `LinearCA K G A ≃ₐ[K] Matrix ι ι (MonoidAlgebra K G)`.
- [`Papers/arxiv_2011_14191/Restriction.lean`](Papers/arxiv_2011_14191/Restriction.lean): right-coset product decomposition `(G → A) ≃ (G ⧸ H → H → A)`, restriction of linear-sofic subshifts and linear CAs to subgroups containing memory sets, and transfer of closedness, limit sets, stability, nilpotency, topological mixing, SFT property, and finite-dimensionality.
- [`Papers/arxiv_2011_14191/SpaceTime.lean`](Papers/arxiv_2011_14191/SpaceTime.lean): topological transitivity rigidity for finite-dimensional linear subshifts, general space-time inverse system `(Σ_{Ω, n})`, surjectivity of backward-orbit projection onto `Ω(τ)`, the closed image property for linear CAs, DCC characterization of linear SFTs, and `IsLinearMarkovType`.
- [`Papers/arxiv_2011_14191/GardenOfEden.lean`](Papers/arxiv_2011_14191/GardenOfEden.lean): Linear Garden of Eden theorem (`isPreInjectiveOn_of_surjective_of_hasFoelnerSets` and `surjective_of_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets`) over groups satisfying `TauCeti.HasFoelnerSets`.
- [`Papers/arxiv_2011_14191/NoetherianMarkov.lean`](Papers/arxiv_2011_14191/NoetherianMarkov.lean): annihilator Galois connection and double-annihilator involution, Markov-to-Hilbert lemma, Noetherian group-ring characterization of `IsLinearMarkovType`, Noetherianity of Markov groups, Philip Hall's theorem, permanence under subgroups, quotients, finite and cyclic extensions, inductive proof along a polycyclic series (Remark 6.6), and virtually solvable TFAE.
- [`Papers/arxiv_2011_14191/LimitSetNilpotency.lean`](Papers/arxiv_2011_14191/LimitSetNilpotency.lean): countable space-time inverse system, `limitSetLinearSubshift`, limit-set theorems for finitely generated groups and linear-sofic subshifts, nilpotency vs. `Ω(τ) = {0}`, five-way nilpotency TFAE under topological mixing, and joint non-vacuity checks over `Multiplicative ℤ`, `FreeGroup (Fin 2)`, and `Multiplicative ℚ`.
- [`Papers/arxiv_2011_14191/PreInjectiveLimitSet.lean`](Papers/arxiv_2011_14191/PreInjectiveLimitSet.lean): pre-injectivity characterization of `Ω(τ)` over virtually polycyclic groups (Corollary 1.7) with a concrete `DihedralGroup 0` witness.
- [`Papers/arxiv_2011_14191/Examples.lean`](Papers/arxiv_2011_14191/Examples.lean): infinite-dimensional counterexamples to DCC and the closed image property, product linear CAs `prodLinearCA`, Examples (1)–(3), and Subsection 7.3 counterexamples and repairs.
- Shared reusable `PaperLib` modules used by this formalization:
  - `PaperLib.Dynamics.Topological.ChainRecurrence` (`Dynamics.limitSet`, `IsStable`, `IsNilpotentMap`, `IsPointwiseNilpotent`, recurrence hierarchy `Per ⊆ Rec ⊆ NW ⊆ CR ⊆ Ω`, and `eq_univ_of_isClosed_isInvariant_nonempty_interior`)
  - `PaperLib.LinearAlgebra.AffineSpace.InverseLimit` (`AffineSubspace.nonempty_inverseLimit_linear`, finite-dimensional affine Mittag–Leffler lemma)
  - `PaperLib.RingTheory.Noetherian.HallGroupRing` (Noetherianity of group rings under finite/cyclic extensions and virtually polycyclic groups, non-Noetherianity of `FreeGroup (Fin 2)`)
  - `PaperLib.GroupTheory.Amenable.Elementary` (`TauCeti.HasFoelnerSets.of_isVirtuallyPolycyclic`)

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2011_14191` unless otherwise noted.

| Source Section / Item | Informal Statement | Lean Declaration(s) | File |
|:--- |:--- |:--- |:--- |
| §1, Equation (1.1) | SFTs defined by memory set `D` and patterns `P` | `sftSet`, `sftLinearSubshift` | `Basic.lean` |
| §1, Equation (1.2) | Cellular automata and linear CAs via finite memory set | `HasMemorySet`, `IsCellularAutomaton`, `HasLinearMemorySet`, `IsLinearCA`, `IsLinearCAOn` | `Basic.lean` |
| §1, §5, Theorem 1.1 | Countable `G`, finite-dim `A`: SFT iff decreasing chains stabilize at `Σ` | `isSFT_iff_dcc_of_countable` | `SpaceTime.lean` |
| §1, §5, Corollary 1.2 | Countable `G`, finite-dim `A`: all linear subshifts SFT iff DCC holds | `forall_isSFT_iff_dcc_of_countable`, `IsLinearMarkovType` | `SpaceTime.lean` |
| §1, §5, Theorem 1.3 | `G` is of `K`-linear Markov type iff `K[G]` is one-sided Noetherian | `isLinearMarkovType_iff_isNoetherianRing`, `isLinearMarkovType_iff_isNoetherianRing_mulOpposite` | `NoetherianMarkov.lean` |
| §1, §5, Corollary 1.4 | Polycyclic-by-finite groups are of `K`-linear Markov type | `isLinearMarkovType_of_isVirtuallyPolycyclic`, `isLinearMarkovType_of_isPolycyclic` | `NoetherianMarkov.lean` |
| §1, §5, Theorem 1.5 | `G` f.g., finite-dim `A`: properties (i)–(v) of `Ω(τ)` | `isSubshift_limitSet`, `image_limitSet_eq_of_isLinearCAOn`, `recurrence_hierarchy_subset_limitSet_of_isLinearCAOn`, `isStable_of_isSFT_limitSet_of_fg`, `isStable_of_finiteDimensional_limitSet_of_fg`, `limitSet_properties_of_fg` | `LimitSetNilpotency.lean` |
| §1, §5, Corollary 1.6 | Arbitrary `G`, linear-sofic `Σ`: properties (i)–(v) of `Ω(τ)` | `isStable_of_isSFT_limitSet_of_isLinearSofic`, `isStable_of_finiteDimensional_limitSet_of_isLinearSofic`, `limitSet_properties_of_isLinearSofic` | `LimitSetNilpotency.lean` |
| §1, §5, Corollary 1.7 | Virtually polycyclic `G`, strongly irred. `Σ`: `Ω(τ)` is largest `τ`-invariant strongly irred. subshift on which `τ` is pre-injective | `linearSubshiftRestrictEndo`, `limitSetLinearSubshift_isGreatest_stronglyIrreducible_preInjective`, `nonvacuity_pre_injective_limit_set_dihedral_zero` | `PreInjectiveLimitSet.lean` |
| §1, §5, Theorem 1.8 | Linear-sofic `Σ`, finite-dim `A`: `τ` nilpotent iff `Ω(τ) = {0}` | `isNilpotentMap_iff_limitSet_eq_singleton_zero_of_isLinearSofic` | `LimitSetNilpotency.lean` |
| §1, §5, Theorem 1.9 | Infinite f.g. `G`, mixing `Σ`, finite-dim `A`: 5-way TFAE for nilpotency | `tfae_isNilpotentMap_of_fg_of_isTopologicallyMixing` | `LimitSetNilpotency.lean` |
| §1, §5, Corollary 1.10 | Infinite `G`, mixing linear-sofic `Σ`, finite-dim `A`: 5-way TFAE for nilpotency | `tfae_isNilpotentMap_of_isLinearSofic_of_isTopologicallyMixing`, `nonvacuity_char_nilpotent_top` | `LimitSetNilpotency.lean` |
| §2.2, Proposition 2.1 | Topologically transitive finite-dim linear subshift is `{0}` | `eq_bot_of_isTopologicallyTransitive_of_finiteDimensional` | `SpaceTime.lean` |
| §2.3, Lemma 2.2 | SFT base change `Σ(D, P) = Σ(E, Σ_E)` for `D ⊆ E` | `sftSet_eq_sftSet_patternSet` | `Basic.lean` |
| §2.3, Lemma 2.3 | Linear SFT admits linear subspace defining patterns | `exists_submodule_sftSet_eq` | `Basic.lean` |
| §2.3, Proposition 2.4 | Finitely generated `G`: finite-dim linear subshifts are SFTs | `isSFT_of_fg_of_finiteDimensional` | `Basic.lean` |
| §2.3, Corollary 2.5 | Subshift of constant configurations is SFT iff `G` is f.g. | `isSFT_constLinearSubshift_iff_fg` | `Basic.lean` |
| §2.4, Lemma 2.6 | Coset factorization and closed-image equivalence under restriction to `H` | `restrictSubshift`, `restrictAmbientCA`, `isClosed_image_iff_restrictAmbientCA` | `Restriction.lean` |
| §2.5, Lemma 2.7 | Coset product decomposition of `Ω(τ)` and nilpotency under restriction | `restrictCA`, `limitSetUniformEquivPiRestrictCA`, `isNilpotentMap_iff_restrictCA` | `Restriction.lean` |
| §2.5, Proposition 2.8 | `LCA(G, A) ≃ₐ[K] Mat_d(K[G])` and nilpotency equivalence | `linearCAAlgEquivMatrix`, `isNilpotent_iff_matrix_isNilpotent` | `Basic.lean` |
| §3.1, Lemma 3.1 | Inverse limit of nonempty finite-dim affine spaces is nonempty | `AffineSubspace.nonempty_inverseLimit_linear` | `PaperLib` |
| §3.2, Definition 3.2 | General space-time inverse system `(Σ_{Ω, n})` | `spaceTimeSpace`, `spaceTimeHoriz`, `spaceTimeVert`, `spaceTimeTrans` | `SpaceTime.lean` |
| §3.2, Definition 3.3 | Countable space-time inverse system `(Σ_{i, j})` | `countableSpaceTimeSpace`, `countableSpaceTimeHoriz`, `countableSpaceTimeVert` | `LimitSetNilpotency.lean` |
| §3.3, Proposition 3.4 | Canonical map `Φ` from inverse limit onto `Ω(τ)` is surjective | `BackwardOrbit`, `backwardOrbitHead`, `surjective_backwardOrbitHead` | `SpaceTime.lean` |
| §4, Theorem 4.1 | Closed image property for linear CAs with finite-dim alphabet | `isClosed_image_of_isLinearCA`, `isClosed_range_iterate_of_isLinearCAOn` | `SpaceTime.lean` |
| §5, Equations (5.1)–(5.4), Lemma 5.1 | Annihilator Galois connection and `((Σ^⊥)^⊥) = Σ` | `caAnnihilatorSubshift`, `subshiftLeftIdeal`, `caAnnihilatorSubshift_subshiftLeftIdeal` | `NoetherianMarkov.lean` |
| §5, Lemma 5.2 | Left ideal `Γ ≤ K[G]` with SFT annihilator is finitely generated | `idealAnnihilatorSubshift`, `fg_ideal_of_isSFT_idealAnnihilator` | `NoetherianMarkov.lean` |
| §5 (Linear Garden of Eden theorem, Ceccherini-Silberstein–Coornaert 2012) | Surjectivity vs. pre-injectivity on strongly irreducible linear SFTs | `isPreInjectiveOn_of_surjective_of_hasFoelnerSets`, `surjective_of_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets` | `GardenOfEden.lean` |
| §6, Corollary 6.1 | Groups of `K`-linear Markov type are Noetherian, f.g., countable | `IsLinearMarkovType.forall_fg_subgroup`, `.wellFoundedGT_subgroup`, `.fg`, `.countable` | `NoetherianMarkov.lean` |
| §6, Lemma 6.2 | Finite-index permanence of `IsLinearMarkovType` | `isLinearMarkovType_of_finiteIndex` | `NoetherianMarkov.lean` |
| §6, Lemma 6.3 | Cyclic-quotient permanence of `IsLinearMarkovType` | `isLinearMarkovType_of_normal_isCyclic_quotient` | `NoetherianMarkov.lean` |
| §6, Proposition 6.4 | Closure under subgroups, quotients, finite and cyclic extensions | `IsLinearMarkovType.subgroup`, `.of_surjective`, `.quotient`, `isLinearMarkovType_closure_properties` | `NoetherianMarkov.lean` |
| §6, Corollary 6.5 | Virtually solvable `G`: `K`-linear Markov iff Noetherian iff polycyclic-by-finite | `tfae_isLinearMarkovType_of_isVirtuallySolvable` | `NoetherianMarkov.lean` |
| §6, Remark 6.6 | Inductive proof of Corollary 1.4 via Lemma 6.2 and Lemma 6.3 (using Theorem 1.3 and `MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient`) | `isLinearMarkovType_of_isPolycyclic_inductive`, `isLinearMarkovType_of_isVirtuallyPolycyclic_inductive` | `NoetherianMarkov.lean` |
| §7.1 | Infinite-dim `A`: DCC fails for linear subshifts of `A^G` | `piLinearSubshift`, `exists_strictAnti_linearSubshift_of_not_finiteDimensional` | `Examples.lean` |
| §7.2 | Nonperiodic `G`, infinite-dim `A`: linear CA with non-closed image | `shiftSubLinearCA`, `not_isClosed_range_shiftSubLinearCA`, `exists_not_isClosed_range_linearCA_of_not_finiteDimensional` | `Examples.lean` |
| §7.3, Equation (7.1), Examples (1)–(3) | Product linear CA `τ_f = ∏ f`, finite/infinite pointwise nilpotency, Examples (1)–(3) | `prodLinearCA`, `limitSet_prodLinearCA`, `isNilpotentMap_prodLinearCA_iff`, `isPointwiseNilpotent_prodLinearCA_iff_of_finite`, `isPointwiseNilpotent_prodLinearCA_iff_of_infinite`, `exists_limitSet_zero_not_isPointwiseNilpotent`, `exists_shiftDown_linearMap_of_not_finiteDimensional`, `shiftDownLinearMap`, `exists_image_limitSet_ssubset_limitSet` | `Examples.lean` |

## Verification

From the package directory:

```bash
lake build --no-ansi -q Papers_arxiv_2011_14191
```

From a workspace providing `runLinter` and `axioms`:

```bash
lake exe runLinter --no-build \
  Papers.arxiv_2011_14191.Basic \
  Papers.arxiv_2011_14191.Restriction \
  Papers.arxiv_2011_14191.SpaceTime \
  Papers.arxiv_2011_14191.GardenOfEden \
  Papers.arxiv_2011_14191.NoetherianMarkov \
  Papers.arxiv_2011_14191.LimitSetNilpotency \
  Papers.arxiv_2011_14191.PreInjectiveLimitSet \
  Papers.arxiv_2011_14191.Examples
lake exe axioms \
  --module Papers.arxiv_2011_14191.Basic \
  --module Papers.arxiv_2011_14191.Restriction \
  --module Papers.arxiv_2011_14191.SpaceTime \
  --module Papers.arxiv_2011_14191.GardenOfEden \
  --module Papers.arxiv_2011_14191.NoetherianMarkov \
  --module Papers.arxiv_2011_14191.LimitSetNilpotency \
  --module Papers.arxiv_2011_14191.PreInjectiveLimitSet \
  --module Papers.arxiv_2011_14191.Examples
```
