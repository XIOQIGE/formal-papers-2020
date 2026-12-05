# On the canonical formula of C Lévi-Strauss, II (`arXiv:2002.12813v1`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, exact sequences, quaternion and binary polyhedral classifications, finite $\mathrm{SL}_2(\mathbb{F}_p)$ / three-strand braid quotients, and canonical-formula calculation in Jack Morava's *On the canonical formula of C Lévi-Strauss, II* (`arXiv:2002.12813v1`).

## Source & Attribution

- **Title**: *On the canonical formula of C L\'evi-Strauss, II*
- **Author(s)**: Jack Morava
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2002.12813 (`arXiv:2002.12813v1`, 2020-02-27); arXiv math.CT (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`main.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Statements use canonical shared types from `Mathlib`, `TauCeti`, and `PaperLib` (including `ℍ[ℝ]`, `unitary ℍ[ℝ]`, `Quaternion.lipschitzSubring ℝ`, `HurwitzQuaternion`, `Quaternion.binaryDihedralUnitarySubgroup 2`, `Quaternion.binaryTetrahedralSubgroup`, `Quaternion.binaryOctahedralSubgroup`, `Quaternion.binaryIcosahedralSubgroup`, `alternatingGroup.kleinFour`, `Equiv.Perm`, `Matrix.SpecialLinearGroup`, `Matrix.specialUnitaryGroup`, `Matrix.specialOrthogonalGroup`, `TauCeti.BraidGroup`, and `SymAlg`).
- **Mathematical coverage**: Formalizes every mathematical definition, construction, exact-sequence/group-isomorphism claim, exercise, proposition, and computation in §1.2, §3.1.1–§3.1.3, §3.2.1–§3.2.2, §3.2 Remark (the `SU(2) ≤ SL₂(ℂ)` and `SU(2) / {±1} ≃* SO(3)` double-cover identifications), §3.3, §3.4.1–§3.4.3, §3.5, §4.1, and §4.2.1, together with compiling disproofs in `Errata.lean` for statement discrepancies documented in [Formalization Notes](#formalization-notes).
- **Outside mathematical theorem scope**: Non-formal prose sections and passing analogies—specifically §1.1 (anthropological examples of the canonical formula), §2 (philosophical discussion of translation and cognitive condensation), the parenthetical sentence in §3.2 Remark noting that $\mathrm{SL}_2(\mathbb{C})$ double-covers the identity component of the Lorentz group, §4.2.2–§4.2.3 (closing remarks on Thom singularity theory and cognitive recursion), and the §Appendix quotation from Lévi-Strauss (1955)—do not state formal mathematical theorems and are not formalized.

## Module Overview

All modules live under `namespace Papers.arxiv_2002_12813` and are re-exported by [`Papers/arxiv_2002_12813.lean`](Papers/arxiv_2002_12813/):

| Module | Paper Section(s) | Mathematical Content |
| :--- | :--- | :--- |
| [`GroupGlossaryAndExact.lean`](Papers/arxiv_2002_12813/GroupGlossaryAndExact.lean) | §3.1.1–§3.1.3 | `MulAut.innerAut` (`In(G) ⊴ Aut(G)`, `G / Z(G) ≃* In(G)`), `GroupExtension` / `AddGroupExtension`, `GroupExtension.Splitting`, unique twisting `s.conjAct : K →* MulAut H`, `H ⋊[s.conjAct] K ≃* G` |
| [`SmallGroupExtensions.lean`](Papers/arxiv_2002_12813/SmallGroupExtensions.lean) | §3.3 Ex (ii)–(iii), §3.4.1 | `0 → ℤ →ⁿ ℤ → Cₙ → 0`, `\|Σₙ\| = n!`, Klein four-group `V ⊂ A₄` (`C₂ × C₂ ≃* V` non-uniqueness), split extensions `Σ₃ ≃* C₃ ⋊ C₂`, `A₄ ≃* V ⋊ C₃` (`(I σ²)² = J σ`), `Σ₄ ≃* V ⋊ Σ₃`, `A₄ → Σ₄` ladder |
| [`QuaternionsAndOrders.lean`](Papers/arxiv_2002_12813/QuaternionsAndOrders.lean) | §3.2.1–§3.2.2 | Quaternion basis table, `ℝ⁴`/`ℂ²` decompositions, inverse `q⁻¹ = \|q\|⁻² q^*`, polar isomorphisms for `ℍˣ`, `ℝˣ`, `ℂˣ`, Lipschitz and Hurwitz subrings of `ℍ[ℝ]` |
| [`JordanAndRotations.lean`](Papers/arxiv_2002_12813/JordanAndRotations.lean) | §3.2.2, §3.2 Remark | Jordan product `{u, v}` (`SymAlg` equivalence, Jordan identity, non-associativity), Jordan ratio `{u : v} = {u, v^*}`, `ℍ[ℝ] ↪ M₂(ℂ)`, maximal compact `SU(2) ≤ SL₂(ℂ)`, `SU(2) / {±1} ≃* SO(3)` |
| [`BinaryPolyhedralUnits.lean`](Papers/arxiv_2002_12813/BinaryPolyhedralUnits.lean) | §3.2.1, §3.3 | `Q = {±1, ±i, ±j, ±k} ≃* QuaternionGroup 2` as Lipschitz units, `2·T = A₂₄` as Hurwitz units, invariance of `-1 ∈ Q` under `Aut(Q)` |
| [`SpecialOctahedralAndLambda.lean`](Papers/arxiv_2002_12813/SpecialOctahedralAndLambda.lean) | §3.3, §3.4.2, §4.2.1 | The `24` special elements `IsSpecialBinaryOctahedral` (`2·O = 2·T ⊔ special24`), `I, J, σ = (ijk)`, anti-automorphism `λ = * I σ²`, algebra extension `Aut(Q) →* (ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ])` |
| [`PolyhedralExactSequences.lean`](Papers/arxiv_2002_12813/PolyhedralExactSequences.lean) | §3.3, §3.4.1 | `1 → C₂ → Q → V → 1` (non-split), `In(Q) ≃* V`, `(I σ²)² = J σ` in `Aut(Q)`, split `1 → Q → 2·T → C₃ → 1` (`2·T ≃* Q ⋊ C₃`), `1 → 2·T → 2·O → C₂ → 1` |
| [`PolyhedralQuotients.lean`](Papers/arxiv_2002_12813/PolyhedralQuotients.lean) | §3.4.1 | Cube-diagonal actions `Aut(Q) →* Σ₄` and `2·O →* Σ₄`, `1 → C₂ → 2·O → Σ₄ → 1`, `1 → C₂ → 2·T → A₄ → 1`, `1 → Q → 2·O → Σ₃ → 1`, centers of `2·T` and `2·O` |
| [`PolyhedralAutomorphisms.lean`](Papers/arxiv_2002_12813/PolyhedralAutomorphisms.lean) | §3.4.3, §4.2.1 | `Aut(Q) ≃* Σ₄ ≃* Aut(2·T)`, `In(2·O) ≃* Σ₄`, `Aut(2·O) ≃* C₂ × Σ₄`, `Aut(2·O) ↠ Σ₃` |
| [`FiniteSL2AndBraid.lean`](Papers/arxiv_2002_12813/FiniteSL2AndBraid.lean) | §3.5 | `Σ₃ ≃* SL₂(𝔽₂)`, `2·T ≃* SL₂(𝔽₃)`, `2·I ≃* SL₂(𝔽₅)`, `1 → Pₙ → 𝔹ₙ → Σₙ → 1`, `1 → ℤ → 𝔹₃ → PSL₂(ℤ) → 1`, `1 → ℤ → 𝔹₃ → SL₂(ℤ) → 1`, `𝔹₃ → SL₂(𝔽₃) → Aut(2·O)` |
| [`CanonicalFormula.lean`](Papers/arxiv_2002_12813/CanonicalFormula.lean) | §1.2, §4.1, §4.2.1 | Valence `Φ_x(a) = 2⁻¹/²(x - a)`, exact unit/special characterization (`a ≠ x ∧ a ≠ -x`) and surjectivity onto `special24`, Proposition 1.2 on `(1, i, j, k)` (real and `2·O` forms), fixed-`λ` classification at `x = 1`, `Aut(Q)`-equivariance and `C₃` cyclic variants |
| [`Errata.lean`](Papers/arxiv_2002_12813/Errata.lean) | §1.2, §3.2, §3.4–§4.1 | Compiling counterexamples on canonical carriers for all source statement discrepancies |

## Main Results

- **Canonical Formula (Proposition 1.2 & §4.1)**: `canonicalFormula_basis` and `canonicalFormula_basis_oct` prove `{Φ_{λ(1)}(λ(i)) : Φ_{λ(j)}(λ(k))} = {Φ_1(k) : Φ_{i⁻¹}(j)}` on `ℍ[ℝ]` and bundled inside `Quaternion.binaryOctahedralSubgroup`, while `isSpecialBinaryOctahedral_iff_exists_valenceUnitary` shows `Φ_x(a)` surjects onto all `24` special elements of `2·O` precisely on non-antipodal pairs `a ≠ x ∧ a ≠ -x` (`valence_mem_unitary_iff`).
- **Fixed-`λ` Classification & `Aut(Q)` Equivariance (§4.2.1)**: `canonicalFormulaHolds_lambdaMap_one_iff` classifies all tuples `(1, a, y, b) ∈ Q⁴` satisfying the formula with fixed `λ = * I σ²`; `canonicalFormulaHolds_mulAutQ_orbit` and `canonicalFormulaHolds_cyclic_variants` reconcile `(1, i, j, k)`, `(1, j, k, i)`, and `(1, k, i, j)` under `C₃ ⊂ Σ₃ ⊂ Aut(Q)`.
- **Polyhedral Extensions, Automorphisms & Braid Quotients (§3.4–§3.5)**: `binaryOctPerm4Extension`, `innerAutBinaryOctEquivPerm4`, `mulAutBinaryOctEquivC2ProdPerm4`, `perm3EquivSL2ZMod2`, `binaryTetEquivSL2ZMod3`, `binaryIcosaEquivSL2ZMod5`, `braid3ToPSL2ZExtension`, `braid3ToSL2ZExtension`, and `natCard_range_braid3ToMulAutBinaryOct`.
- **Source Discrepancies**: See [Formalization Notes](#formalization-notes) for the nine recorded statement discrepancies and their compiling counterexamples in [`Errata.lean`](Papers/arxiv_2002_12813/Errata.lean).

## Formalization Notes

All line and section references below refer to the compiled text of `main.tex` (`arXiv:2002.12813v1`, 2020-02-27). Counterexamples are formalized and verified under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2002_12813/Errata.lean).

### 1. Domain of the valence map $\Phi_x(a) \in 2 \cdot O$ (§1.2, lines 91–95)

- **Source statement**: For elements $x, a \in Q$, the text states $x, a \mapsto \Phi_x(a) = 2^{-1/2}(x - a) \in 2 \cdot O$ without explicitly excluding equal or antipodal pairs.
- **Clarification**: For $x, a \in Q$, $\Phi_x(a) \in \mathrm{unitary}(\mathbb{H})$ (and hence $\Phi_x(a) \in 2 \cdot O$) holds if and only if $a \neq x$ and $a \neq -x$ ([`valence_mem_unitary_iff`](Papers/arxiv_2002_12813/CanonicalFormula.lean#L167-L170)). Specifically, $\Phi_1(1) = 0$ has norm $0$ and $\Phi_1(-1) = \sqrt{2}$ has norm $\sqrt{2}$. On the canonical example $(1, i, j, k)$, all four pairs satisfy the non-antipodal condition.
- **Counterexample**: [`erratum_valence_nonunitary_examples`](Papers/arxiv_2002_12813/Errata.lean#L69-L80) proves $\Phi_1(1) \notin \mathrm{unitary}(\mathbb{H})$ and $\Phi_1(-1) \notin \mathrm{unitary}(\mathbb{H})$.

### 2. Fixed $\lambda$ versus $\mathrm{Aut}(Q)$-conjugated $\lambda$ on cyclic variants (§1.2, lines 96–102; §4.2.1, lines 560–566)

- **Source statement**: Proposition 1.2 states the identity for general $\{x, a, y, b\} \subset Q$ with the fixed anti-automorphism $\lambda = *I\sigma^2$, while §4.2.1 notes that variants of the formula fixing $x = 1$ are reconciled by cyclic permutations in $\Sigma_3 \subset \Sigma_4 \cong \mathrm{Aut}(Q)$.
- **Clarification**: For fixed $\lambda = *I\sigma^2$ and $x = 1$, a tuple $(1, a, y, b) \in Q^4$ satisfies the canonical formula if and only if $b \in Q \setminus \{\pm 1\}$, $y = \lambda(b)$, and $a = -\lambda(y)$ ([`canonicalFormulaHolds_lambdaMap_one_iff`](Papers/arxiv_2002_12813/CanonicalFormula.lean#L473-L561)). Consequently, with fixed $\lambda$, the cyclic permutations $(1, j, k, i)$ and $(1, k, i, j)$ do not satisfy the identity verbatim; conjugating $\lambda$ by $c_3 \in C_3 \subset \mathrm{Aut}(Q)$ ([`canonicalFormulaHolds_mulAutQ_orbit`](Papers/arxiv_2002_12813/CanonicalFormula.lean#L723-L728), [`canonicalFormulaHolds_cyclic_variants`](Papers/arxiv_2002_12813/CanonicalFormula.lean#L759-L770)) makes every cyclic variant hold.
- **Counterexample**: [`erratum_fixed_lambda_cyclic_counterexample`](Papers/arxiv_2002_12813/Errata.lean#L84-L137) disproves the fixed-$\lambda$ identity on $(1, j, k, i)$ and $(1, k, i, j)$.

### 3. Basis multiplication typo $jk = i = -kh$ (§3.2.1, line 271)

- **Source statement**: The display reads $jk = i = -kh$.
- **Clarification**: Typographical letter `h` for `j`: the quaternion relation is $jk = i = -kj$, formalized in [`quat_basis_mul_table`](Papers/arxiv_2002_12813/QuaternionsAndOrders.lean#L83-L93).

### 4. Exponent sign in $\{u : v\} = |v|^{-2} \{u, v^{-1}\}$ (§3.2.2, line 332)

- **Source statement**: The text writes $\{u : v\} = \{u, v^*\} = |v|^{-2}\{u, v^{-1}\}$.
- **Clarification**: Since $v^{-1} = |v|^{-2} v^*$ for $v \neq 0$, the exact relations are $\{u, v^{-1}\} = |v|^{-2}\{u : v\}$ ([`jordanProd_inv_eq_normSq_inv_smul_jordanRatio`](Papers/arxiv_2002_12813/JordanAndRotations.lean#L225-L227)) and $\{u : v\} = |v|^{2}\{u, v^{-1}\}$ for $v \neq 0$ ([`jordanRatio_eq_normSq_smul_jordanProd_inv`](Papers/arxiv_2002_12813/JordanAndRotations.lean#L231-L235)).
- **Counterexample**: [`erratum_jordanRatio_inv_exponent`](Papers/arxiv_2002_12813/Errata.lean#L144-L162) verifies $\{1 : 2\} = 2 \neq \frac{1}{8} = |2|^{-2}\{1, 2^{-1}\}$.

### 5. Typographical prime in left distributivity of the Jordan ratio (§3.2.2, line 336)

- **Source statement**: The first distributivity equation reads $\{u + u' : v\} = \{u : v\} + \{u : v'\}$.
- **Clarification**: The prime is on $u'$ rather than $v$: left distributivity is $\{u + u' : v\} = \{u : v\} + \{u' : v\}$ ([`jordanRatio_add_left`](Papers/arxiv_2002_12813/JordanAndRotations.lean#L239-L241)).
- **Counterexample**: [`erratum_jordanRatio_add_left_typo`](Papers/arxiv_2002_12813/Errata.lean#L166-L171) verifies $\{1 + i : 1\} \neq \{1 : 1\} + \{1 : j\}$.

### 6. Quotient of $2 \cdot O$ by $C_2 = \{\pm 1\}$ (§3.4.1, line 460)

- **Source statement**: The first exact sequence displayed for $2 \cdot O$ reads $1 \to C_2 \to 2 \cdot O \to 2 \cdot T \to 1$.
- **Clarification**: The quotient of $2 \cdot O$ by its central subgroup $C_2 = \{\pm 1\}$ is the octahedral rotation group $O \cong \Sigma_4$ ([`binaryOctPerm4Extension`](Papers/arxiv_2002_12813/PolyhedralQuotients.lean#L408-L415)), while $2 \cdot T$ embeds as the index-$2$ normal subgroup in $1 \to 2 \cdot T \to 2 \cdot O \to C_2 \to 1$ ([`binaryOctSignExtension`](Papers/arxiv_2002_12813/PolyhedralExactSequences.lean#L408-L418)).
- **Counterexample**: [`erratum_no_shortExact_c2_binaryOct_binaryTet`](Papers/arxiv_2002_12813/Errata.lean#L230-L264) proves that no short exact sequence $1 \to C_2 \to 2 \cdot O \to 2 \cdot T \to 1$ exists for any homomorphisms.

### 7. Inner and full automorphism groups of $2 \cdot O$ (§3.4.3, line 483; §4.2.1, lines 559–560)

- **Source statement**: §3.4.3 states $\mathrm{Aut}(2 \cdot O) \cong C_2 \times (2 \cdot T \cong A_{24})$, and §4.2.1 refers to $A_{24}$ as the inner automorphism group of $2 \cdot O$.
- **Clarification**: Because $Z(2 \cdot O) = \{\pm 1\}$ ([`center_binaryOctahedralSubgroup`](Papers/arxiv_2002_12813/PolyhedralQuotients.lean#L424-L427)) and $2 \cdot O / \{\pm 1\} \simeq \Sigma_4$, the inner automorphism group is $\mathrm{In}(2 \cdot O) \simeq \Sigma_4$ ([`innerAutBinaryOctEquivPerm4`](Papers/arxiv_2002_12813/PolyhedralAutomorphisms.lean#L347-L353)), and the full automorphism group is $\mathrm{Aut}(2 \cdot O) \simeq C_2 \times \Sigma_4$ ([`mulAutBinaryOctEquivC2ProdPerm4`](Papers/arxiv_2002_12813/PolyhedralAutomorphisms.lean#L558-L588)). Consequently, the induced homomorphism $\mathrm{SL}_2(\mathbb{F}_3) \to \mathrm{Aut}(2 \cdot O)$ in §3.5 (lines 497–498) has kernel $\{\pm I\}$ ([`ker_sl2ZMod3ToMulAutBinaryOct`](Papers/arxiv_2002_12813/FiniteSL2AndBraid.lean#L749-L793)) and image of order $12$ ([`natCard_range_braid3ToMulAutBinaryOct`](Papers/arxiv_2002_12813/FiniteSL2AndBraid.lean#L797-L812)).
- **Counterexamples**: [`erratum_innerAutBinaryOct_not_iso_binaryTet`](Papers/arxiv_2002_12813/Errata.lean#L268-L271) and [`erratum_mulAutBinaryOct_not_iso_c2_prod_binaryTet`](Papers/arxiv_2002_12813/Errata.lean#L288-L342) prove $\mathrm{In}(2 \cdot O) \not\simeq 2 \cdot T$ and $\mathrm{Aut}(2 \cdot O) \not\simeq C_2 \times (2 \cdot T)$.

### 8. Kernel generator for $\mathbb{B}_3 \to \mathrm{SL}_2(\mathbb{Z})$ (§3.5, lines 494–496, 514–515)

- **Source statement**: The text displays $1 \to \mathbb{Z} \xrightarrow{t} \mathbb{B}_3 \to \mathrm{SL}_2(\mathbb{Z}) \to 1$ with $t(1) = (aba)^2 = (ab)^3$ (the full twist).
- **Clarification**: The full twist `fullTwist 3` generates the kernel of $\mathbb{B}_3 \to \mathrm{PSL}_2(\mathbb{Z})$ ([`braid3ToPSL2ZExtension`](Papers/arxiv_2002_12813/FiniteSL2AndBraid.lean#L594-L605)), whereas under the lift $\mathbb{B}_3 \to \mathrm{SL}_2(\mathbb{Z})$ sending $\sigma_0 \mapsto T$ and $\sigma_1 \mapsto (t')^{-1}$, `fullTwist 3` maps to $-I \in \mathrm{SL}_2(\mathbb{Z})$ ([`braid3ToSL2Z_fullTwist`](Papers/arxiv_2002_12813/FiniteSL2AndBraid.lean#L654-L656)), and the kernel of $\mathbb{B}_3 \to \mathrm{SL}_2(\mathbb{Z})$ is generated by $(\mathrm{fullTwist}\;3)^2$ ([`braid3ToSL2Z_ker`](Papers/arxiv_2002_12813/FiniteSL2AndBraid.lean#L670-L687), [`braid3ToSL2ZExtension`](Papers/arxiv_2002_12813/FiniteSL2AndBraid.lean#L700-L715)).
- **Counterexample**: [`erratum_braid3_fullTwist_not_ker_SL2Z`](Papers/arxiv_2002_12813/Errata.lean#L370-L451) proves `braid3ToSL2Z (fullTwist 3) ≠ 1` and that no surjection $\mathbb{B}_3 \to \mathrm{SL}_2(\mathbb{Z})$ has kernel generated by `fullTwist 3`.

### 9. Signs of the two intermediate Jordan ratios in §4.1 (lines 536–547)

- **Source statement**: Evaluating at $(1, i, j, k)$, §4.1 writes $\{\Phi_1(i) : \Phi_j(k)\} = \frac{1}{2}(j - k)$ and $\{\Phi_1(k) : \Phi_{i^{-1}}(j)\} = -\frac{1}{2}(i + j)$.
- **Clarification**: Under $\{u : v\} = \{u, v^*\}$, we have $\{1 : q\} = \{1, -q\} = -q$ for $q \in \{i, j, k\}$, so the two intermediate Jordan ratios carry the opposite signs $-\frac{1}{2}(j - k)$ ([`jordanRatio_valence_one_i_j_k`](Papers/arxiv_2002_12813/CanonicalFormula.lean#L324-L330)) and $+\frac{1}{2}(i + j)$ ([`jordanRatio_valence_one_k_inv_i_j`](Papers/arxiv_2002_12813/CanonicalFormula.lean#L334-L343)). Because $\lambda$ is $\mathbb{R}$-linear, both negations cancel and the main formula on $(1, i, j, k)$ holds as stated ([`canonicalFormula_basis`](Papers/arxiv_2002_12813/CanonicalFormula.lean#L353-L359)).
- **Counterexample**: [`erratum_jordanRatio_one_i_j_k_sign`](Papers/arxiv_2002_12813/Errata.lean#L458-L473) proves both disequalities.
