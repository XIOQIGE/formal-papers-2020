# On Quaternion Algebras over Some Extensions of Quadratic Number Fields (`arXiv:2004.01040v1`)

Lean 4 formalization of every compiled definition, lemma, proposition, remark, and theorem of
Vincenzo Acciaro, Diana Savin, Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras
over some extensions of quadratic number fields"* (`arXiv:2004.01040v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or
megatheorems.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Vincenzo Acciaro,
Diana Savin, Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras over some
extensions of quadratic number fields"* (`arXiv:2004.01040v1`, submitted 2020-04-01). Every entry
targets compiled TeX and is paired with a compiling counterexample in
`namespace Papers.arxiv_2004_01040` verified under standard Lean axioms.

---

### 1. Proposition 2.1 (, `main.tex`, lines 215–220): Archimedean Ramification over General Number Fields

- **Source statement (`arXiv:2004.01040v1`)**: Defines the reduced discriminant ideal
  $D_{H_K(a, b)}$ of a quaternion algebra $H_K(a, b)$ over a number field $K$ as the product of all
  prime ideals of $\mathcal{O}_K$ that ramify in $H_K(a, b)$ (`main.tex`, lines 211–213), and states
  in Proposition 2.1 that $H_K(a, b)$ splits if and only if $D_{H_K(a, b)} = \mathcal{O}_K$.
- **Note**: Over a number field $K$ with real places, a quaternion algebra can be unramified
  at every finite prime ideal while ramifying at an even positive number of real infinite places.
  Over $K = \mathbb{Q}(\sqrt{5})$ (`QuadraticAlgebra ℚ 5 0`), Hamilton's algebra $H_K(-1, -1)$ is
  unramified at every finite prime ideal (including the inert dyadic prime $(2)$, which has local
  degree $2$ over $\mathbb{Q}_2$) so $D_{H_K(-1, -1)} = \mathcal{O}_K$, yet $H_K(-1, -1)$ ramifies
  at both real embeddings and is therefore a division algebra rather than $M_2(K)$.
- **Formalization & Counterexample**:
  - Repaired general theorem: `isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real`
    adds unramifiedness at all real infinite places (`∀ w: {w: InfinitePlace K // w.IsReal},
    ¬ IsRamifiedAtRealPlace K a b w`), with specializations
    `isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_of_unramified_real` and
    `isSplitQuaternion_natCast_iff_reducedDiscrIdeal_eq_one` (covering all positive prime-pair
    algebras $H_K(p, q)$ studied in Sections 2 and 3) as well as the unconditional rational case
    `isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one` (via Hilbert reciprocity).
  - Compiling counterexample: `counterexample_reducedDiscrIdeal_eq_one_sqrt5` in
    [`Preliminaries.lean`](Papers/arxiv_2004_01040/Preliminaries.lean).

---

### 2. Proof of Propositions 3.2–3.4 (–, `main.tex`, lines 949–957): The $\alpha = -1$ Case in Cubic Kummer Extensions

- **Source statement (`arXiv:2004.01040v1`)**: Propositions 3.2–3.4 assume $\varepsilon$ is a
  primitive cube root of unity, $F = \mathbb{Q}(\varepsilon)$, and $\alpha$ is a cubefree integer
  (written $\alpha \in K \setminus \{0, 1\}$, intending $\alpha \in \mathbb{Z} \setminus \{0, 1\}$),
  and set $K = F(\sqrt[3]{\alpha})$. The proof of Proposition 3.2 (`main.tex`, lines 956–957) states
  that $[K : F] = 3$ and $\mathrm{Gal}(K / \mathbb{Q}) \cong S_3$.
- **Note**: The integer $\alpha = -1$ is cubefree (no prime cube $p^3$ divides $-1$) and lies
  in $\mathbb{Z} \setminus \{0, 1\}$, but $(-1)^3 = -1$ already has a cube root in $\mathbb{Q}
  \subseteq F$. Taking $\beta = -1$ gives $K = F(\beta) = F$, so $[K : F] = 1 \neq 3$ and
  $|\mathrm{Gal}(K / \mathbb{Q})| = 2 \neq 6 = |S_3|$. Nevertheless, the conclusions of
  Propositions 3.2–3.4 remain valid even for $\alpha = -1$ because $[K : F] = 1$ is still odd and
  Remark 3.1 applies verbatim.
- **Formalization & Counterexample**:
  - Propositions 3.2–3.4 (`isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_one_iff`,
    `isDivisionQuaternion_adjoin_cubeRoot_prime_two_of_mod_eight_eq_three_iff`,
    `isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_three_iff`) are proved without
    needing $\alpha \neq -1$ (using `finiteDimensional_and_odd_finrank_adjoin_cubeRoot`).
  - The full Galois structure $[K : F] = 3$, $[K : \mathbb{Q}] = 6$, and
    $\mathrm{Gal}(K / \mathbb{Q}) \cong D_3 \cong S_3$ is proved with the amended hypothesis
    `α ≠ -1` in `adjoin_cubeRoot_galois_dihedralThree_of_cubefree`, and the $\alpha = -1$ collapse
    is verified in `counterexample_adjoin_cubeRoot_neg_one`
    ([`MainResults.lean`](Papers/arxiv_2004_01040/MainResults.lean)).

---

### 3. Proposition 3.7 (, `main.tex`, line 1006): Typographical $H_K(p, q)$ for $H_K(p, 2)$

- **Source statement (`arXiv:2004.01040v1`)**: Given $p \equiv 3 \pmod 8$ an odd prime (with no
  parameter $q$ introduced in the hypotheses), Proposition 3.7 writes *"Then the quaternion algebra
  $H_K(p, q)$ is a division algebra if and only if $(\frac{\Delta_F}{p}) = 1$ or $d \equiv 1
  \pmod 8$."* Its proof (`main.tex`, lines 1009–1010) explicitly cites Proposition 2.7
  (`$H_{\mathbb{Q}(\sqrt{d})}(p, 2)$`).
- **Note**: $q$ is a typographical slip for $2$. If $q$ is treated as an arbitrary prime,
  taking $F = \mathbb{Q}(\sqrt{-3})$ ($d = -3$, $\Delta_F = -3$), $K = F(\sqrt[3]{2})$, $p = 19$
  ($19 \equiv 3 \pmod 8$ and $(\frac{-3}{19}) = 1$), and $q = 17$ ($17 \equiv 1 \pmod 4$ and
  $(\frac{19}{17}) = (\frac{2}{17}) = 1$) satisfies the right-hand side while $H_{\mathbb{Q}}(19, 17)$
  and hence $H_K(19, 17)$ split.
- **Formalization & Counterexample**:
  - Amended statement for $H_K(p, 2)$:
    `isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_three_iff` (plus its
    $p \equiv 5 \pmod 8$ companion
    `isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_five_iff`).
  - Compiling counterexample for unbound odd prime $q$: `counterexample_prop_3_7_unbound_q` in
    [`MainResults.lean`](Papers/arxiv_2004_01040/MainResults.lean).

---

### 4. Theorem 3.9 (, `main.tex`, lines 1025–1041): Summary Conditions for Prime-Pair Algebras $H_K(p, q)$

- **Source statement (`arXiv:2004.01040v1`)**: Assumes $p$ and $q$ are two distinct odd prime
  integers (`main.tex`, line 1026) and states that $H_K(p, q)$ is a division algebra if and only if
  one of three conditions holds:
  1. $p$ or $q \equiv 1 \pmod 4$, $(\frac{p}{q}) = -1$, and $(\frac{\Delta_F}{p}) = 1$ or
     $(\frac{\Delta_F}{q}) = 1$;
  2. $p \equiv 3 \pmod 8$, and $(\frac{\Delta_F}{p}) = 1$ or $d \equiv 1 \pmod 8$;
  3. $p \equiv q \equiv 3 \pmod 4$, $(\frac{q}{p}) \neq 1$, and $(\frac{\Delta_F}{p}) = 1$ or
     $d \equiv 1 \pmod 8$.
- **Discrepancies**:
  1. **Condition 2 omits $q = 2$ while the preamble restricts to odd primes**: Condition 2 is copied
     from Proposition 3.7 (where the second parameter is $q = 2$) without recording $q = 2$. For
     distinct odd primes, Condition 2 is independent of $q$ and fails: over $F = \mathbb{Q}(\sqrt{-3})$
     ($d = -3$, $\Delta_F = -3$) and $K = F(\sqrt[3]{2})$ ($\ell = 3$), $(p, q) = (19, 17)$ satisfies
     Condition 2 ($19 \equiv 3 \pmod 8$ and $(\frac{-3}{19}) = 1$), yet $H_K(19, 17)$ splits because
     $17 \equiv 1 \pmod 4$ and $(\frac{19}{17}) = 1$.
  2. **Condition 3 omits the symmetric $(\frac{p}{q}) \neq 1$ branch**: When $p \equiv q \equiv 3
     \pmod 4$ are distinct primes, quadratic reciprocity gives $(\frac{q}{p}) (\frac{p}{q}) = -1$.
     If $(\frac{q}{p}) = 1$, then $(\frac{p}{q}) = -1 \neq 1$ and $H_K(p, q) \cong H_K(q, p)$ is a
     division algebra iff $(\frac{\Delta_F}{q}) = 1$ or $d \equiv 1 \pmod 8$. Over
     $F = \mathbb{Q}(\sqrt{-3})$ ($d = -3 \not\equiv 1 \pmod 8$, $\Delta_F = -3$) and
     $K = F(\sqrt[3]{2})$, taking $(p, q) = (3, 7)$ gives $3 \equiv 7 \equiv 3 \pmod 4$,
     $(\frac{7}{3}) = 1$ (so Condition 3 fails), $3 \equiv 3 \pmod 8$ with $(\frac{-3}{3}) = 0 \neq 1$
     (so Condition 2 also fails), and Condition 1 fails, yet $H_K(3, 7) \cong H_K(7, 3)$ is a
     division algebra because $(\frac{3}{7}) = -1$ and $(\frac{-3}{7}) = 1$.
- **Formalization & Counterexamples**:
  - Repaired distinct-odd-primes theorem: `isDivisionQuaternion_targetExtension_odd_primes_iff`
    (removing the unguarded $q$-independent branch and including the symmetric
    $(\frac{p}{q}) \neq 1 \wedge ((\frac{\Delta_F}{q}) = 1 \vee d \equiv 1 \pmod 8)$ subcase).
  - Repaired all-primes theorem: `isDivisionQuaternion_targetExtension_primes_iff` (classifying
    $H_K(p, q)$ for all positive primes $p, q$, including $q = 2$ and $p = 2$ across both
    $3 \pmod 8$ and $5 \pmod 8$ as well as $p = q$).
  - Compiling counterexamples to both directions of the literal printed disjunction:
    `counterexample_thm_3_9_case2_odd_primes` and `counterexample_thm_3_9_case3_asymmetric` in
    [`MainResults.lean`](Papers/arxiv_2004_01040/MainResults.lean).

## Source & Attribution

- **Title**: *On quaternion algebras over some extensions of quadratic number fields*
- **Author(s)**: Vincenzo Acciaro, Diana Savin, Mohammed Taous, Abdelkader Zekhnini
- **Copyright**: Copyright © 2020 Vincenzo Acciaro, Diana Savin, Mohammed Taous, Abdelkader Zekhnini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.01040 (`arXiv:2004.01040v1`, submitted 2020-04-01); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2004_01040` and are
  re-exported by [`Papers/arxiv_2004_01040.lean`](Papers/arxiv_2004_01040/).
- **Carriers**: Quaternion algebras are stated directly on Mathlib's `ℍ[F, a, b]`, number-field
  completions and rings of integers on `HeightOneSpectrum.adicCompletion`, `InfinitePlace`, and
  `𝓞 K`, quadratic number fields on `QuadraticAlgebra ℚ (d : ℚ) 0` and general number fields via
  `IsQuadraticFieldWithRadicand`, Legendre symbols on `legendreSym`, class groups and Hilbert class
  fields on `ClassGroup (𝓞 F)` and `TauCeti.ClassFieldTheory.hilbertClassField`, and dihedral
  Galois groups on `DihedralGroup ℓ`.
- **Statement Discrepancies**: Minor statement discrepancies in Proposition 2.1 (archimedean
  ramification over general number fields), the proof of Propositions 3.2–3.4 ($\alpha = -1$),
  Proposition 3.7 (typographical $H_K(p, q)$ for $H_K(p, 2)$), and Theorem 3.9 (missing $q = 2$
  guard in Condition 2 and symmetric $(\frac{p}{q}) \neq 1$ subcase in Condition 3) are documented
  with compiling Lean counterexamples in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source item (`arXiv:2004.01040v1`) | Module | Key Lean declarations (`Papers.arxiv_2004_01040`) |
|:--- |:--- |:--- |
| Section 1: $H_F(a,b)$, norm, division & splitting criteria | [`Preliminaries.lean`](Papers/arxiv_2004_01040/Preliminaries.lean) | `IsSplitQuaternion`, `IsSplitOver`, `IsDivisionQuaternion`, `finrank_quaternion_eq_four`, `norm_eq_mul_star`, `normForm_coordinates`, `divisionRingOfIsDivisionQuaternion`, `isDivisionQuaternion_iff_isDomain`, `isDivisionQuaternion_iff_normForm_eq_zero` |
| Section 2: local ramification, $D_{H_K(a,b)}$, small-ramified $\mathbb{Q}$-algebras | [`Preliminaries.lean`](Papers/arxiv_2004_01040/Preliminaries.lean) | `IsRamifiedAtFinitePlace`, `IsRamifiedAtRealPlace`, `reducedDiscrIdeal`, `ratReducedDiscr`, `dvd_two_mul_of_prime_dvd_ratReducedDiscr`, `IsSmallRamifiedRatQuat` |
| Proposition 2.1 | [`Preliminaries.lean`](Papers/arxiv_2004_01040/Preliminaries.lean) | `isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real`, `isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one`, `counterexample_reducedDiscrIdeal_eq_one_sqrt5` |
| Proposition 2.2 | [`Preliminaries.lean`](Papers/arxiv_2004_01040/Preliminaries.lean) | `isSplitQuaternion_iff_conic_has_point`, `isSplitQuaternion_iff_exists_mul_sq_add_mul_sq_eq_one` |
| Proposition 2.3 | [`Preliminaries.lean`](Papers/arxiv_2004_01040/Preliminaries.lean) | `isSplitQuaternion_iff_mem_range_norm_splittingField`, `isSplitQuaternion_iff_exists_quadraticAlgebra_norm` |
| Proposition 2.4 | [`Preliminaries.lean`](Papers/arxiv_2004_01040/Preliminaries.lean) | `isSplitQuaternion_or_isDivisionQuaternion`, `isDivisionQuaternion_iff_not_isSplitQuaternion` |
| Lemma 2.5 (, items i–iii) | [`RatDiscriminants.lean`](Papers/arxiv_2004_01040/RatDiscriminants.lean) | `ratReducedDiscr_primes_of_mod_four_eq_three`, `ratReducedDiscr_prime_two_of_mod_eight_eq_three`, `ratReducedDiscr_primes_of_mod_four_eq_one`, `isSmallRamifiedRatQuat_primes_of_mod_four_eq_one` |
| Proposition 2.6 | [`QuadraticAlgebras.lean`](Papers/arxiv_2004_01040/QuadraticAlgebras.lean) | `isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff`, `isDivisionQuaternion_quadraticAlgebra_primes_of_mod_four_eq_one_iff` |
| Proposition 2.7 | [`QuadraticAlgebras.lean`](Papers/arxiv_2004_01040/QuadraticAlgebras.lean) | `isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff`, `isDivisionQuaternion_quadraticAlgebra_prime_two_of_mod_eight_eq_three_iff` |
| Proposition 2.8 | [`QuadraticAlgebras.lean`](Papers/arxiv_2004_01040/QuadraticAlgebras.lean) | `isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff`, `isDivisionQuaternion_quadraticAlgebra_primes_of_mod_four_eq_three_iff` |
| Remark 3.1 | [`MainResults.lean`](Papers/arxiv_2004_01040/MainResults.lean) | `isSplitQuaternion_baseChange_iff_of_odd_finrank`, `isDivisionQuaternion_baseChange_iff_of_odd_finrank` |
| Propositions 3.2–3.4 (–) | [`DihedralExistence.lean`](Papers/arxiv_2004_01040/DihedralExistence.lean), [`MainResults.lean`](Papers/arxiv_2004_01040/MainResults.lean) | `IsCubefreeInt`, `finiteDimensional_and_odd_finrank_adjoin_cubeRoot`, `adjoin_cubeRoot_galois_dihedralThree_of_cubefree`, `counterexample_adjoin_cubeRoot_neg_one`, `isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_one_iff`, `isDivisionQuaternion_adjoin_cubeRoot_prime_two_of_mod_eight_eq_three_iff`, `isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_three_iff` |
| Theorem 3.5 | [`DihedralInfiniteFamily.lean`](Papers/arxiv_2004_01040/DihedralInfiniteFamily.lean) | `infinite_dihedral_extensions_sepClosure`, `infinite_dihedral_extensions_containing_quadratic`, `infinite_dihedral_extensions_of_radicand` |
| Propositions 3.6–3.8 (–) | [`DihedralExistence.lean`](Papers/arxiv_2004_01040/DihedralExistence.lean), [`MainResults.lean`](Papers/arxiv_2004_01040/MainResults.lean) | `IsTargetQuadraticExtension`, `isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_one_iff`, `isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_three_iff`, `counterexample_prop_3_7_unbound_q`, `isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_three_iff` |
| Theorem 3.9 | [`MainResults.lean`](Papers/arxiv_2004_01040/MainResults.lean) | `isDivisionQuaternion_targetExtension_odd_primes_iff`, `isDivisionQuaternion_targetExtension_primes_iff`, `counterexample_thm_3_9_case2_odd_primes`, `counterexample_thm_3_9_case3_asymmetric`, `witness_main_theorem_dihedral_branch`, `witness_main_theorem_unramified_abelian_branch` |
