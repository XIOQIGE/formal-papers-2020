# On $p$-Groups of Maximal Class (`arXiv:2006.15737v2`)

Lean 4 formalization of Noureddine Snanou, *On p-groups of maximal class* (`arXiv:2006.15737v2`),
under module root `Papers.arxiv_2006_15737` (`Papers/arxiv_2006_15737/`).

## Formalization Notes

The notes below record statement discrepancies and typographical notes encountered while formalizing
Noureddine Snanou, *On p-groups of maximal class*, `arXiv:2006.15737v2` (`main.tex`,
version `v2`, updated 2022-10-04).

### 1. Statement Discrepancies Repaired with Explicit Hypotheses

#### 1.1 Corollary 5.1 (`main.tex` lines 122–124, 506–508, and 558–567)

- **Compiled source (`arXiv:2006.15737v2`, `main.tex` lines 558–562 and 122–124)**:
  > Let $G$ be a $CGZ$-group of order $p^n$ and exponent $p$, where $p \ge 3$. Then $G$ possesses a
  > unique characteristic elementary abelian subgroup of index $p$. In this case, we have
  > necessary $n \le p$.
  In the Introduction (`main.tex` lines 122–124) and Section 5 (`lines 506–508`), the paper summarizes
  this as *"any $CGZ$-group of order $p^n$ and exponent $p$ (where $3 \le n \le p$) admits a unique
  characteristic elementary abelian subgroup of index $p$"*.
- **Observation**: The upper bound $n \le p$ holds unconditionally for every $CGZ$-group of order
  $p^n$ and exponent $p$ ($p \ge 3$). However, existence and uniqueness of a characteristic
  elementary abelian subgroup of index $p$ fail at $n = 3$: in any nonabelian group $G$ of order
  $p^3$ and exponent $p$, $|G / Z(G)| = p^2$ and $\mathrm{Aut}(G)$ acts transitively on the $p + 1$
  maximal subgroups (all of which are elementary abelian of order $p^2$), so no index-$p$ subgroup
  is characteristic. In particular, existence and uniqueness hold for $4 \le n \le p$ (which forces
  $p \ge 5$).
- **Counterexample (`Papers/arxiv_2006_15737/CGZGroups.lean`)**:
  `Papers.arxiv_2006_15737.cgz_heisenberg_zmod_three_counterexample` proves that
  `TauCeti.HeisenbergGroup (ZMod 3)` is a $CGZ$-group of order $3^3$ and exponent $3$ that
  possesses no characteristic subgroup of index $3$.
- **Formalized statements**:
  - `Papers.arxiv_2006_15737.natCard_exp_le_prime_of_isCGZGroup_of_exponent` proves $n \le p$
    under $p \ge 3$ and $\exp(G) = p$.
  - `Papers.arxiv_2006_15737.existsUnique_characteristic_elementaryAbelian_index_prime_of_isCGZGroup`
    adds `(hn : 4 ≤ n)` and proves both $n \le p$ and unique existence of a characteristic
    elementary abelian subgroup of index $p$ (`Group.firstTwoStepCentralizer G`).
  - `Papers.arxiv_2006_15737.isCGZGroup_unipotentShiftFiveThree` instantiates the theorem
    non-vacuously at $p = 5, n = 4$ on `Group.UnipotentShiftFiveThree`.

#### 1.2 Proposition 5.3 (`main.tex` lines 532–536)

- **Compiled source (`arXiv:2006.15737v2`, `main.tex` lines 532–536)**:
  > Let $G$ be a $p$-group of order $p^n > p^4$ and exponent $p$. Then $G$ is a $CGZ$-group if and
  > only if all proper nonabelian subgroups of $G$ have maximal class.
- **Observation**: By definition (`main.tex` lines 504–506), a $CGZ$-group is nonabelian, and
  Proposition 5.3 implicitly assumes the standing nonabelian hypothesis on $G$. Without assuming $G$
  is nonabelian, an elementary abelian $p$-group of order $p^n > p^4$ satisfies the proper
  nonabelian subgroup condition vacuously while failing to be a $CGZ$-group.
- **Counterexample (`Papers/arxiv_2006_15737/CGZGroups.lean`)**:
  `Papers.arxiv_2006_15737.not_isCGZGroup_fin_five_zmod_three` proves on
  `Fin 5 → Multiplicative (ZMod 3)` (order $3^5 > 3^4$, exponent $3$) that every proper subgroup is
  abelian while `¬ IsCGZGroup 3 (Fin 5 → Multiplicative (ZMod 3))`.
- **Formalized statement**:
  `Papers.arxiv_2006_15737.isCGZGroup_iff_forall_proper_nonabelian_isMaximalClassPGroup` makes the
  standing nonabelian hypothesis `(hG_nonab : ¬ IsMulCommutative G)` explicit.

#### 1.3 Remark 4.1(2) (`main.tex` lines 452–455)

- **Compiled source (`arXiv:2006.15737v2`, `main.tex` lines 452–455)**:
  > Let $G$ be a $p$-group of maximal class, $|G| > p^4$. Let $M$ be a maximal subgroup of $G$ and
  > let $M_1$ be the fundamental subgroup of $M$. Then $|G : M_1| = p^2$ and $M_1 \trianglelefteq G$
  > so $M_1 = \Phi(G) < G_1$, and we get $M_1 = G_1 \cap M$.
- **Observation**: At the start of Section 4 (`main.tex` lines 424–426), the fundamental subgroup is
  defined for $p$-groups of maximal class of order $> p^3$, and Proposition 4.2
  (`main.tex` lines 474–476) applies Remark 4.1(2) only after showing that the maximal subgroup
  $M \ne G_1$ is of maximal class. As written, Remark 4.1(2) quantifies over all maximal subgroups
  $M$ of $G$ without assuming $M$ is of maximal class. Taking $M = G_1$ when $G_1$ is abelian gives
  $K_2(M) = K_4(M) = 1$, so $M_1 = C_M(K_2(M) / K_4(M)) = M = G_1$, which has index
  $|G : M_1| = p \ne p^2$ and satisfies $M_1 = G_1 \cap M = G_1 \ne \Phi(G)$.
- **Compiling counterexamples (`Papers/arxiv_2006_15737/FundamentalSubgroup.lean`)**:
  - Odd prime ($p = 3$, $|G| = 3^5 = 243 > 3^4$):
    `Papers.arxiv_2006_15737.counterexample_unguarded_coatom_cyclotomicThreeFive` on
    `CyclotomicThreeFive` ($(\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}) \rtimes (\mathbb{Z}/3\mathbb{Z})$),
    where $M = G_1 \cong (\mathbb{Z}/9\mathbb{Z})^2$ has $M_1 = M$, index $3 \ne 3^2$, and
    $M_1 \ne \Phi(G)$.
  - Even prime ($p = 2$, $|G| = 2^5 = 32 > 2^4$):
    `Papers.arxiv_2006_15737.counterexample_unguarded_coatom_dihedral_sixteen` on
    `DihedralGroup 16`, where $M = G_1 \cong \mathbb{Z}/16\mathbb{Z}$ has $M_1 = M$, index
    $2 \ne 2^2$, and $M_1 \ne \Phi(G)$.
- **Formalized statement**: `Papers.arxiv_2006_15737.firstTwoStepCentralizer_coatom_eq_frattini_and_inf`
  adds `(hM_max : IsMaximalClassPGroup p M)` and proves $|G : M_1| = p^2$, $M_1 \trianglelefteq G$,
  $M_1 = \Phi(G) < G_1$, and $M_1 = G_1 \cap M$.

#### 1.4 Order-$p^2$ Boundary in Section 3 (Remark 3.1(2), Quotient Paragraph, and Corollary 3.1)

- **Compiled source (`arXiv:2006.15737v2`, `main.tex` lines 211–213, 259, 265–269, 294–296)**:
  Line 211 defines a group of order $p^m$ to be of maximal class when $\mathrm{cl}(G) = m - 1 > 1$
  (so $m \ge 3$, matching Berkovich, *Groups of Prime Power Order*, Vol. 1, §9, and canonical
  `IsMaximalClassPGroup p G`), whereas line 212 remarks *"Of course, any group of order $p^2$ and
  any nonabelian p-group of order $p^3$ have maximal class"* (cyclic groups of order $p^2$ do not
  satisfy $|Z(G)| = p$ or Proposition 3.1). Under $\mathrm{cl}(G) = m - 1 > 1$ ($m \ge 3$), three
  statements in Section 3 require excluding the abelian order-$p^2$ case:
  1. **Remark 3.1(2) (`main.tex` line 259)**: *"A p-group $G$ of order $p^n$ has exactly
     $n + p - 1$ nontrivial normal subgroups if and only if it is of maximal class
     \cite[exercie 0.30]{Ber1}."* Following Berkovich's convention where "nontrivial subgroup" means
     proper non-identity subgroup ($1 < N < G$), at $n = 2$ the Klein four-group
     $(\mathbb{Z}/2\mathbb{Z})^2$ has $3 = 2 + 2 - 1$ proper non-identity normal subgroups while
     having nilpotency class $1$.
     - **Counterexample**: `Papers.arxiv_2006_15737.proper_nontrivial_normal_zmod_two_prod_counterexample`.
     - **Formalized statement**: `Papers.arxiv_2006_15737.natCard_proper_nontrivial_normal_eq_iff_isMaximalClassPGroup`
       states `(hn : 3 ≤ n)`.
  2. **Quotient remark (`main.tex` lines 265–269)**: *"Conversely, let $G$ be a p-group of maximal
     class. If $N$ is a normal subgroup of $G$ of index $\ge p^2$, then $G / N$ has also maximal
     class."* At index $[G : N] = p^2$, $N = K_2(G) = [G, G]$ and $G / N$ is elementary abelian of
     order $p^2$ and class $1$; for $[G : N] \ge p^3$ (matching `main.tex` line 221,
     $4 \le i \le m - 1$), $G / N$ has order $\ge p^3$ and maximal class.
     - **Counterexample**: `Papers.arxiv_2006_15737.quotient_commutator_not_isMaximalClassPGroup_dihedralGroup_four`.
     - **Formalized statement**: `Papers.arxiv_2006_15737.quotient_isMaximalClassPGroup_of_normal_index_ge_cube`
       states `(hidx : p ^ 3 ≤ N.index)` (while `maximalClass_quotient_commutator_elementary_abelian`
       records the index-$p^2$ elementary abelian quotient).
  3. **Corollary 3.1 (`main.tex` lines 294–296)**: *"A $p$-group $G$ is of maximal class if and
     only if $G$ has an element with centralizer of order $p^2$."* In any group $G$ of order $p^2$
     (such as $\mathbb{Z}/4\mathbb{Z}$), $C_G(1) = G$ has order $p^2$ whereas $G$ is abelian.
     - **Counterexample**: `Papers.arxiv_2006_15737.centralizer_prime_sq_zmod_four_counterexample`.
     - **Formalized statements**:
       `Papers.arxiv_2006_15737.isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq`
       (assuming `p ^ 3 ≤ Nat.card G`) and
       `Papers.arxiv_2006_15737.isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq_of_not_isMulCommutative`
       (assuming `¬ IsMulCommutative G`, matching Proposition 3.3).

#### 1.5 Remark 5.1 (`main.tex` lines 551–554)

- **Compiled source (`arXiv:2006.15737v2`, `main.tex` lines 551–554)**:
  States $G_1 = C_G(G_i / G_{i+2})$ for $1 \le i \le n - 2$.
- **Observation**: The fundamental subgroup $G_1 = C_G(K_2(G)/K_4(G))$ is introduced in Section 4
  for maximal-class $p$-groups of order $p^n > p^3$ (so $n \ge 4$).
- **Formalized statement**: `Papers.arxiv_2006_15737.firstTwoStepCentralizer_eq_centralizerMod_fundamentalSeries`
  states `(hn : 4 ≤ n)` alongside `1 ≤ i` and `i ≤ n - 2`.

### 2. Minor Typographical Notes (No Hypothesis Changes)

- **Section 2 prose (`main.tex` lines 159–160)**: $K_i(G) / K_{i+1}(G) \le Z(G / K_i(G))$ is a
  typographical slip for $K_i(G) / K_{i+1}(G) \le Z(G / K_{i+1}(G))$, formalized in
  `Papers.arxiv_2006_15737.central_and_derived_series_basics`.
- **Section 3 prose (`main.tex` lines 263–265 and 278–279)**: *"only one normal subgroup $T$ of
  index $\ge p^{p+1}$"* cites Berkovich, Vol. 1, Theorem 12.9, whose hypothesis is index $= p^{p+1}$
  (as applied in the proof of Proposition 3.2 at lines 278–279). Both the literal $\ge p^{p+1}$
  statement (`isMaximalClassPGroup_of_unique_normal_index_ge_pow_prime_succ`, where uniqueness
  forces $T = \bot$) and Berkovich's $= p^{p+1}$ criterion
  (`isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ`) are formalized.
- **Section 3 overgroup proof (`main.tex` line 349)**: $|M : H| = p^k - 1$ is a typographical slip
  for $|M : H| = p^{k-1}$; in the edge case $H = \{1\}$ and $k = 2$, $|M| = p$ does not satisfy
  $|M| > p$, and choosing $F$ of order $p^2$ directly discharges the hypothesis in
  `Papers.arxiv_2006_15737.isMaximalClassPGroup_of_card_mul_pow_subgroups` without extra
  assumptions.
- **Section 4 index notation (`main.tex` lines 421 and 429)**: $|G, M_i| = p$ and
  $[G_i, G_{i+1}] = p$ are typographical slips for subgroup indices $|G : M_i| = p$ and
  $[G_i : G_{i+1}] = p$, formalized with the intended indices in
  `Papers.arxiv_2006_15737.twoStepCentralizer_section_and_coatom` and
  `Papers.arxiv_2006_15737.fundamentalSeries_elementaryAbelian_and_indices`.
- **Section 5 prose (`main.tex` lines 518, 523, and 539)**: Lemma 5.1 writes *"$CNZ$-group"* and
  the proof of Proposition 5.3 writes *"$CHZ$-group"* as typographical variants for *"$CGZ$-group"*.

## Source & Attribution

- **Title**: *On p-groups of maximal class*
- **Author(s)**: Noureddine Snanou
- **Copyright**: Copyright © 2020 Noureddine Snanou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.15737 (`arXiv:2006.15737v2`, submitted 2020-06-28, updated 2022-10-04); arXiv math.GR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, lemmas, theorems, propositions, corollaries,
remarks, prose criteria, and examples across Sections 2–5 of `arXiv:2006.15737v2`, stated on
shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`IsPGroup`, `Group.IsNilpotent`,
`Group.nilpotencyClass`, `Subgroup.lowerCentralSeries`, `Subgroup.upperCentralSeries`,
`IsMaximalClassPGroup`, `Group.twoStepCentralizer`, `Group.firstTwoStepCentralizer`, and
`TauCeti.HeisenbergGroup`).

All theorems are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Preliminaries.lean`)**: centralizer/normalizer basics, the $N/C$-theorem
  (`ncHom`, `ncHom_injective`), central and derived series properties, Definition 2.2 ($c = 0, 1$),
  Lemma 2.1 (lower and upper central series TFAE), Theorem 2.1, Corollary 2.1, automorphism
  $p$-divisibility bounds for groups of order $p^2$ and $p^3$, and Berkovich Lemma 1.1
  ($|G| = p |G'| |Z(G)|$).
- **Section 3 (`MaximalClassNormal.lean`, `MaximalClassSubgroups.lean`)**: central-series coincidence
  and elementary abelian abelianization, Proposition 3.1, Remark 3.1(1)–(2), Berkovich Theorem 12.9,
  maximal-class quotients by normal subgroups of index $\ge p^3$, Proposition 3.2, Suzuki's
  Proposition 3.3, Corollary 3.1, Propositions 3.4–3.5, Lemma 3.1, Proposition 3.6 and the
  overgroup corollary, Propositions 3.7–3.11, and joint witness instantiation on
  `Group.UnipotentShiftFiveThree` (order $5^4$).
- **Section 4 (`FundamentalSubgroup.lean`)**: Lemma 4.1 (maximality of $M_i$), definition of $G_1$
  and Blackburn series $G_i$, Proposition 4.1 (isomorphism invariance of $G_1$), Corollary 4.1
  (characteristicity of $G_1$), Remark 4.1(1)–(2), Lemma 4.2 (Berkovich Theorem 9.6(e)),
  Propositions 4.2–4.4, together with intended-domain witnesses `DihedralGroup 16` and
  `CyclotomicThreeFive`.
- **Section 5 (`CGZSubgroups.lean`, `CGZPrimeThree.lean`, `CGZCommutator.lean`, `CGZGroups.lean`)**:
  definition of `IsCGZGroup`, Proposition 5.1, Lemma 5.1, Proposition 5.2, Proposition 5.3 (with
  elementary abelian counterexample `Fin 5 → Multiplicative (ZMod 3)`), Proposition 5.4
  ($[G, G]$ abelian via regularity / $p = 3$ degree bounds), Remark 5.1, and Corollary 5.1 ($n \le p$
  and unique characteristic elementary abelian index-$p$ subgroup for $4 \le n \le p$, with the
  $n = 3$ boundary witness `TauCeti.HeisenbergGroup (ZMod 3)` and $p = 5, n = 4$ non-vacuity
  witness `Group.UnipotentShiftFiveThree`).

## Convention & Index Alignment

- **Lower central series**: The paper's $1$-indexed chain $G = K_1(G) \ge K_2(G) \ge \dots$ aligns
  with Mathlib's $0$-indexed `Subgroup.lowerCentralSeries` via
  $K_i(G) = (\top : \mathrm{Subgroup}\;G).\mathrm{lowerCentralSeries}\;(i - 1)$ for $i \ge 1$.
  Although Mathlib defines the element commutator as $\⁅x, y⁆ = x y x^{-1} y^{-1}$ rather than
  $x^{-1} y^{-1} x y$, the generated commutator subgroup $\⁅X, Y⁆$, lower/upper central series, and
  nilpotency class coincide identically.
- **Fundamental subgroup and Blackburn series**: The fundamental subgroup $G_1$ is represented by
  `Group.firstTwoStepCentralizer G` ($C_G(\gamma_1(G) / \gamma_3(G))$), and Section 4's unified
  sequence $G_1, G_2 = K_2(G), \dots, G_n = K_n(G)$ is `Papers.arxiv_2006_15737.fundamentalSeries`.
- **CGZ-groups**: `IsCGZGroup p G` requires `Finite G`, `IsPGroup p G`, `¬ IsMulCommutative G`, and
  `Subgroup.centralizer (H : Set G) = (Subgroup.center ↥H).map H.subtype` for every nonabelian
  subgroup $H \le G$.

## Module Structure

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2006_15737/Preliminaries.lean` | Section 2 (lines 126–207) | `ncHom`, `ncHom_injective`, `isNilpotent_and_nilpotencyClass_eq_tfae`, `nilpotent_pgroup_properties`, `lowerCentralSeries_le_of_normal_index_eq_pow`, `natCard_eq_prime_mul_commutator_mul_center_of_abelian_index_prime` |
| `Papers/arxiv_2006_15737/MaximalClassNormal.lean` | Section 3, part 1 (lines 209–309) | `maximalClass_properties`, `isMaximalClassPGroup_of_unique_normal_natCard`, `natCard_proper_nontrivial_normal_eq_iff_isMaximalClassPGroup`, `isMaximalClassPGroup_of_unique_normal_index_Icc`, `isMaximalClassPGroup_of_centralizer_eq_self`, `isMaximalClassPGroup_iff_exists_natCard_centralizer_eq_prime_sq`, `isMaximalClassPGroup_of_nonabelian_cube_centralizer_lt` |
| `Papers/arxiv_2006_15737/MaximalClassSubgroups.lean` | Section 3, part 2 (lines 310–409) | `isMaximalClassPGroup_of_normalizer`, `not_isMaximalClassPGroup_of_cyclic_center_quotient`, `isMaximalClassPGroup_of_relIndex_prime_subgroups`, `exponent_quotient_eq_prime_of_normal_index_cube`, `isMaximalClassPGroup_of_abelian_index_prime`, `isMaximalClassPGroup_of_maximalClass_index_prime`, `isMaximalClassPGroup_of_natCard_eq_prime_pow_four_iff`, `unipotentShiftFiveThree_exercises_witness` |
| `Papers/arxiv_2006_15737/FundamentalSubgroup.lean` | Section 4 (lines 410–500) | `map_firstTwoStepCentralizer_le_of_mulEquiv`, `firstTwoStepCentralizer_characteristic_of_maximalClass`, `fundamentalSeries`, `firstTwoStepCentralizer_quotient_of_card_ge_pow_four`, `firstTwoStepCentralizer_coatom_eq_frattini_and_inf`, `maximalSubgroups_partition_of_prime_add_one_lt`, `le_firstTwoStepCentralizer_or_isMaximalClassPGroup_of_prime_sq_lt`, `exponent_firstTwoStepCentralizer_eq_exponent`, `cyclotomicThreeFive_section_four_witness` |
| `Papers/arxiv_2006_15737/CGZSubgroups.lean` | Section 5, part 1 (lines 502–524) | `IsCGZGroup`, `IsCGZGroup.of_mulEquiv`, `isCGZGroup_of_natCard_eq_prime_pow_four_of_exponent_of_indecomposable`, `isCGZGroup_of_subgroup` |
| `Papers/arxiv_2006_15737/CGZPrimeThree.lean` | Section 5 ($p = 3$ commutator helper) | `isMulCommutative_commutator_of_isMaximalClassPGroup_three` |
| `Papers/arxiv_2006_15737/CGZCommutator.lean` | Section 5, Prop 5.4 (lines 547–549) | `isMulCommutative_commutator_of_isMaximalClassPGroup_of_isCGZGroup`, `isMulCommutative_firstTwoStepCentralizer_of_isMaximalClassPGroup_of_isCGZGroup` |
| `Papers/arxiv_2006_15737/CGZGroups.lean` | Section 5, Prop 5.2–Cor 5.1 (lines 526–568) | `isCGZGroup_iff_isMaximalClassPGroup_and_exists_abelian_index_prime`, `isCGZGroup_iff_forall_proper_nonabelian_isMaximalClassPGroup`, `not_isCGZGroup_fin_five_zmod_three`, `firstTwoStepCentralizer_eq_centralizerMod_fundamentalSeries`, `natCard_exp_le_prime_of_isCGZGroup_of_exponent`, `existsUnique_characteristic_elementaryAbelian_index_prime_of_isCGZGroup`, `cgz_heisenberg_zmod_three_counterexample`, `isCGZGroup_unipotentShiftFiveThree` |

See `## Formalization Notes` for boundary notes and compiling counterexamples.
