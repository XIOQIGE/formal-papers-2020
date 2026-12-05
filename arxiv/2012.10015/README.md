# Formalization of `arXiv:2012.10015` — *A Gallery of Gaussian Periods*

- **Paper**: Ellen Eischen and Stephan Ramon Garcia, *A Gallery of Gaussian Periods*
  ([arXiv:2012.10015v1](https://arxiv.org/abs/2012.10015), *Proceedings of Bridges 2020:
  Mathematics, Art, Music, Architecture, Education, Culture*)
- **Root module**: `Papers/arxiv-2012.10015.lean` (`Papers.arxiv_2012_10015`)
- **Supporting cyclotomic modules**: `PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism` and
  `PaperLib.NumberTheory.Cyclotomic.RamanujanSum`
- **Axioms & Scope**: Complete, `sorry`-free formalization under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `megatheorem`s and zero open-conjecture hypotheses.
  Every mathematical definition, structural identity, Galois correspondence and coloring theorem,
  dihedral symmetry theorem, cyclotomic Laurent-polynomial and Hausdorff-convergence theorem, and
  concrete example in `arXiv:2012.10015v1` is formalized; non-theorem software descriptions of the
  Swift plotting application and aesthetic commentary carry no mathematical claims.

## Formalization Notes

Ellen Eischen and Stephan Ramon Garcia, *A Gallery of Gaussian Periods*,
[arXiv:2012.10015](https://arxiv.org/abs/2012.10015) (`arXiv:2012.10015v1`).

Each item below records the location in `GaussianFinal.tex`
(`arXiv:2012.10015v1`), a mathematical explanation of the minor typographical or statement
discrepancy, a machine-checked Lean counterexample satisfying all standing assumptions of the
paper, and the amended statement formalized in this development.

---

### 1. Introduction: Omitted Division by $\gcd(n, k)$ in the Third Subscript

1. **Source location**: `arXiv:2012.10015v1` (`GaussianFinal.tex`, line 151):
   > As we explain later in this paper, $\eta_{n, \omega, k}$ is a positive integer multiple of the
   > Gaussian period $\eta_{\frac{n}{\gcd(n, k)}, \omega, k}$, which allows us to preserve certain
   > key structures of interest.
2. **Mathematical explanation**:
   - Dividing each fraction $\frac{\omega^j k}{n}$ in the sum for $\eta_{n, \omega, k}$ by
     $g := \gcd(n, k)$ divides **both** the modulus $n$ and the numerator $k$ by $g$, yielding
     $$\eta_{n, \omega, k} = \frac{\mathrm{ord}_n(\omega)}{\mathrm{ord}_{n / g}(\omega)}\,
       \eta_{\frac{n}{g}, \omega, \frac{k}{g}},$$
     consistent with the formula $\eta_{12, 5, 3m} = 2\eta_{4, 5, m}$ later used in Example 2
     (line 239).
   - Keeping the unreduced third subscript $k$ multiplies the reduced index $k / g$ by $g$ modulo
     $n / g$, which changes the value of the period: for $n = 12$, $\omega = 5$ ($\gcd(5, 12) = 1$),
     and $k = 3$ ($\gcd(12, 3) = 3$), one has $\eta_{12, 5, 3} = 2i = 2\eta_{4, 5, 1}$, whereas
     $\eta_{4, 5, 3} = e^{2\pi i \cdot 3 / 4} = -i$, so $\eta_{12, 5, 3} = -2\eta_{4, 5, 3}$ is not
     a positive integer multiple of $\eta_{4, 5, 3}$.
3. **Lean counterexample (`Papers/arxiv-2012.10015/Examples.lean`)**:
   - `Complex.gaussianPeriod_12_5_3_not_pos_nat_mul_4_5_3`: proves
     `¬ ∃ m : ℕ, 0 < m ∧ gaussianPeriod 12 5 3 = (m : ℂ) * gaussianPeriod 4 5 3`.
4. **Amended statements (`Papers/arxiv-2012.10015/Defs.lean`, `Examples.lean`)**:
   - `Complex.gaussianPeriod_eq_mul_div_gcd`, `Complex.orderOf_div_orderOf_div_gcd_pos`,
     `Complex.isCoprime_div_gcd`, `Complex.gaussianPeriod_mul_divisor`, and
     `Complex.gaussianPeriod_12_5_3_eq_two_mul_4_5_1`.

---

### 2. Example 1: Four $\langle 2 \rangle$-Orbits on $\mathbb{Z}/27\mathbb{Z}$ Rather Than Three

1. **Source location**: `arXiv:2012.10015v1` (`GaussianFinal.tex`, Example 1, line 190):
   > Suppose $n = 27$, $\omega = 2$, and $c = 9$. There are three orbits of $\langle\omega\rangle$
   > acting on $\mathbb{Z}/27\mathbb{Z}$: $\mathcal{O}_1 := (\mathbb{Z}/27\mathbb{Z})^\times$,
   > $\mathcal{O}_0 := \{0\}$, and $\mathcal{O}_{18}:= \{[a] \in \mathbb{Z}/27\mathbb{Z}:
   > 27 > \gcd(a, 27) > 1\}$, and $G(27, 2)$ consists of the three points $\eta_{27, 2, 1}$,
   > $\eta_{27, 2, 0}$, and $\eta_{27, 2, 18}$.
2. **Mathematical explanation**:
   - Since $\gcd(2, 27) = 1$, multiplication by powers of $2$ preserves $\gcd(a, 27)$, splitting the
     eight nonzero non-units of $\mathbb{Z}/27\mathbb{Z}$ into **two** distinct orbits according to
     $3$-adic valuation:
     - $\{9, 18\}$ ($\gcd(a, 27) = 9$, size $2$), the actual $\langle 2 \rangle$-orbit of $[18]$;
     - $\{3, 6, 12, 15, 21, 24\}$ ($\gcd(a, 27) = 3$, size $6$), the $\langle 2 \rangle$-orbit of
       $[3]$.
   - Thus $\langle 2 \rangle$ has **four** orbits on $\mathbb{Z}/27\mathbb{Z}$, and $[3]$ satisfies
     $1 < \gcd(3, 27) = 3 < 27$ while lying outside the orbit of $[18]$.
   - All downstream conclusions in Example 1 remain valid because
     $\eta_{27, 2, 3} = 3\eta_{9, 2, 1} = 3\mu(9) = 0 = \eta_{27, 2, 1}$, so $\mathsf{G}(27, 2)$
     still equals $\{18, 0, -9\}$ and admits a two-coloring with $c = 9$.
3. **Lean counterexamples (`Papers/arxiv-2012.10015/Examples.lean`)**:
   - `Complex.card_orbitRel_quotient_zmod_27`: proves that the quotient of `ZMod 27` by the action
     of $\langle 2 \rangle$ has cardinality `4`.
   - `Complex.three_not_mem_orbit_eighteen_zmod_27` and
     `Complex.orbit_eighteen_ne_nonunit_nonzero_zmod_27`: prove that `(3 : ZMod 27)` satisfies
     `1 < Nat.gcd 3 27 ∧ Nat.gcd 3 27 < 27` yet does not belong to the $\langle 2 \rangle$-orbit of
     `(18 : ZMod 27)`.
4. **Amended statements (`Papers/arxiv-2012.10015/Examples.lean`)**:
   - `Complex.orbit_zero_zmod_27`, `Complex.orbit_eighteen_zmod_27`, `Complex.orbit_three_zmod_27`,
     `Complex.orbit_one_zmod_27`, `Complex.gaussianPeriod_27_2_three`,
     `Complex.gaussianPeriod_27_2_eq`, `Complex.gaussianPeriodSet_27_2`,
     `Complex.ncard_gaussianPeriodSet_27_2`, `Complex.color_eq_27_2_9`,
     `Complex.exists_two_color_compatible_27_2_9`, and `Complex.ncard_image_color_27_2_9_le_two`.

---

### 3. Figure 4 Caption: Typographical Duplication of $z_1$ in the Deltoid Laurent Polynomial

1. **Source location**: `arXiv:2012.10015v1` (`GaussianFinal.tex`, Figure 4 caption, lines 310–311):
   > Sometimes $\mathsf{G}(n, \omega)$ appears to "fill out" the image of a Laurent polynomial
   > $g : \mathbb{T}^{\varphi(d)} \to \mathbb{C}$. Here $g(z_1, z_2) = z_1 + z_1 + 1/(z_1 z_2)$.
2. **Mathematical explanation**:
   - For $d = 3$, $\varphi(3) = 2$ and $\Phi_3(t) = t^2 + t + 1$, so $t^0 \equiv 1$, $t^1 \equiv t$,
     and $t^2 \equiv -1 - t \pmod{\Phi_3(t)}$. By the paper's general definition on lines 286–289,
     the corresponding Laurent polynomial on $\mathbb{T}^2$ is the filled-deltoid map
     $$g(z_1, z_2) = z_1 + z_2 + \frac{1}{z_1 z_2},$$
     whereas the caption prints $z_1 + z_1 + 1/(z_1 z_2) = 2z_1 + 1/(z_1 z_2)$.
   - By the reverse triangle inequality, $|2z_1 + 1/(z_1 z_2)| \ge 2|z_1| - |z_1 z_2|^{-1} = 1$ for
     all $(z_1, z_2) \in \mathbb{T}^2$, so the printed formula misses the entire open unit disk
     (including $0 = g(1, e^{2\pi i / 3})$ and prime-modulus periods such as $\eta_{13, 3, 1}$ with
     $|\eta_{13, 3, 1}| < 1$).
3. **Lean counterexamples (`Papers/arxiv-2012.10015/Asymptotics.lean`)**:
   - `Complex.one_le_norm_typo_deltoid`: proves `1 ≤ ‖(z₁ : ℂ) + (z₁ : ℂ) + ((z₁ : ℂ) * (z₂ : ℂ))⁻¹‖`
     for all `z₁ z₂ : Circle`.
   - `Complex.zero_mem_range_cyclotomicLaurentMap_three`: proves `0 ∈ Set.range (cyclotomicLaurentMap 3)`.
   - `Complex.norm_gaussianPeriod_13_3_1_lt_one` and
     `Complex.gaussianPeriod_13_3_1_not_in_typo_deltoid`: prove for odd prime $p = 13$ and
     $\omega = 3$ ($\mathrm{ord}_{13}(3) = 3 \mid 12$) that `‖gaussianPeriod 13 3 1‖ < 1`, so
     `gaussianPeriod 13 3 1 ∈ gaussianPeriodSet 13 3` lies outside the image of the printed formula.
4. **Amended statements (`Papers/arxiv-2012.10015/Asymptotics.lean`)**:
   - `Complex.cyclotomicLaurentMap_three`, `Complex.range_cyclotomicLaurentMap_three`,
     `Complex.gaussianPeriodSet_3019_239_subset_deltoid`,
     `Complex.gaussianPeriodSet_13063_1347_subset_deltoid`, and
     `Complex.gaussianPeriodSet_9114361_3082638_subset_deltoid`.

## Source & Attribution

- **Title**: *A Gallery of Gaussian Periods*
- **Author(s)**: Ellen Eischen and Stephan Ramon Garcia
- **Source**: [https://arxiv.org/abs/2012.10015](https://arxiv.org/abs/2012.10015) (formalized version: [`arXiv:2012.10015v1`](https://arxiv.org/abs/2012.10015v1), 2020-12-17; published in *Proceedings of Bridges 2020: Mathematics, Art, Music, Architecture, Education, Culture*)
- **Copyright**: Copyright © 2020 Ellen Eischen and Stephan Ramon Garcia (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2012.10015.lean` and `Papers/arxiv-2012.10015/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, examples, and theorems were translated into Lean 4 declarations with machine-checked proofs (and formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Overview

1. **Gaussian Periods, Plot Sets, Coloring Schemes, and CRT Factorization (`Defs.lean`)**:
   - Defines complex Gaussian periods $\eta_{n, \omega, k} = \sum_{j=0}^{d-1} e^{2\pi i \omega^j k / n}$
     (`Complex.gaussianPeriod`), where $d = \mathrm{ord}_n(\omega)$, together with plot sets
     $\mathsf{G}(n, \omega) \subset \mathbb{C}$ (`Complex.gaussianPeriodSet`).
   - Proves periodicity modulo $n$, invariance under multiplication by powers of $\omega$
     (`Complex.gaussianPeriod_mul_pow`), conjugation duality
     $\overline{\eta_{n, \omega, k}} = \eta_{n, \omega, -k}$ (`Complex.star_gaussianPeriod`),
     divisor rescaling
     $\eta_{n, \omega, c k} = \frac{\mathrm{ord}_n(\omega)}{\mathrm{ord}_{n/c}(\omega)} \eta_{n/c, \omega, k}$
     (`Complex.gaussianPeriod_mul_divisor`), and general $\gcd(n, k)$ rescaling
     (`Complex.gaussianPeriod_eq_mul_div_gcd`, `Complex.smul_gaussianPeriodSet_subset`).
   - Models Lutz's modular coloring classes (`Complex.gaussianPeriodColorClass`), compatible
     colorings (`Complex.IsColoringCompatible`), and the induced equivalence relation
     (`Complex.colorEquiv`), proving that the rescaled sub-plot $\mathsf{G}(n/c, \omega)$ lies in a
     single color class (`Complex.smul_gaussianPeriodSet_subset_colorClass`).
   - Proves Chinese Remainder Theorem factorization of both individual Gaussian periods and full
     plot sets $\mathsf{G}(n_1 n_2, \omega) = \mathsf{G}(n_1, \omega) \cdot \mathsf{G}(n_2, \omega)$
     whenever $\gcd(n_1, n_2) = 1$ and $\gcd(\mathrm{ord}_{n_1}(\omega), \mathrm{ord}_{n_2}(\omega)) = 1$
     (`Complex.gaussianPeriod_mul_of_coprime`, `Complex.gaussianPeriodSet_mul_of_coprime`).
2. **Cyclotomic Galois Correspondence and Coloring Invariance (`Galois.lean`)**:
   - Specializes $\mathbb{Q}(\zeta_n) \subseteq \mathbb{C}$ (`Complex.cyclotomicIntermediateField n`
     with primitive root `Complex.cyclotomicZeta n`) to establish $(\mathbb{Z}/n\mathbb{Z})^\times
     \simeq^* \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})$ (`Complex.cyclotomicGalGroupIso`), its
     action on $\sum_j a_j \zeta_n^j$, the Galois correspondence between subgroups $H$ and fixed
     subfields $\mathbb{Q}(\zeta_n)^H$, and the isomorphisms $H \simeq^*
     \mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q}(\zeta_n)^H)$ and $G/H \simeq^*
     \mathrm{Gal}(\mathbb{Q}(\zeta_n)^H/\mathbb{Q})$.
   - Identifies $\eta_{n, \omega, k} = \sum_{\psi \in H} \psi(\zeta_n^k) = \sum_{\psi \in H}
     \psi(\zeta_n)^k \in \mathbb{Q}(\zeta_n)^H$ for $H = \langle \psi_\omega \rangle$
     (`Complex.gaussianPeriod_eq_sum_subgroup`, `Complex.gaussianPeriodAlg_mem_fixedField`).
   - Constructs the surjective restriction homomorphism $\mathrm{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})
     \to^* \mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$ for $c \mid n$
     (`Complex.cyclotomicRestrictHom`, `Complex.cyclotomicRestrictHom_surjective`), proves that
     two units restrict to the same element iff they are congruent modulo $c$
     (`Complex.cyclotomicRestrictHom_eq_iff_modEq`), deduces that all extensions $\Psi$ of a given
     $\psi \in \mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$ assign the same color to
     $\Psi(\eta_{n, \omega, a})$ (`Complex.color_eq_of_cyclotomicRestrictHom_eq`), and identifies
     $\psi_{-1}$ with complex conjugation (`Complex.cyclotomicSubfieldAut_neg_one_eq_conj`,
     `Complex.color_eq_neg_of_conj_orbit`).
3. **Dihedral Symmetry (`Symmetry.lean`)**:
   - Defines the isometric action `Complex.dihedralAct` of `DihedralGroup k` (order $2k$) on
     $\mathbb{C}$ and $k$-fold dihedral symmetry (`Complex.HasDihedralSymmetry`), proving
     equivalence with invariance under complex conjugation and rotation by $2\pi / k$
     (`Complex.hasDihedralSymmetry_iff`).
   - Proves that $\mathsf{G}(n, \omega)$ has $\gcd(|\omega - 1|, n)$-fold dihedral symmetry
     (`Complex.hasDihedralSymmetry_gaussianPeriodSet`) via the shift identity
     $e^{2\pi i / m} \eta_{n, \omega, k} = \eta_{n, \omega, k + n/m}$ for $m \mid \gcd(|\omega - 1|, n)$,
     and verifies the three gallery symmetry orders $18$, $7$, and $11$ for Figure 3.
4. **Small-Scale Examples (`Examples.lean`)**:
   - Formalizes Example 1 ($n = 27, \omega = 2, c = 9$): proves the exact four-orbit partition of
     $\mathbb{Z}/27\mathbb{Z}$ under $\langle 2 \rangle$, closed-form evaluations giving
     $\mathsf{G}(27, 2) = \{18, 0, -9\}$ of cardinality $3$, forced color equality between $18$ and
     $-9$, existence of a two-coloring separating $0$ from $\{18, -9\}$, and the upper bound of at
     most $2$ colors.
   - Formalizes Example 2 ($n = 12, \omega = 5$): proves $\mathsf{G}(4, 5) = \{\pm 1, \pm i\}$,
     $\mathsf{G}(3, 5) = \{2, -1\}$, $\mathsf{G}(12, 5) = \{\pm 2, \pm 2i, \pm 1, \pm i\}$ of
     cardinality $8$, single-colored outer diamond for $c = 3$ with a compatible $2$-coloring, and
     four quarter-turn rotations of $\mathsf{G}(3, 5)$ for $c = 4$ with a compatible $4$-coloring.
5. **Cyclotomic Laurent Polynomials and Asymptotic Filling Out (`Asymptotics.lean`)**:
   - Defines `Complex.cyclotomicRemCoeff` ($t^k \equiv \sum_{j=0}^{\varphi(d)-1} b_{k,j} t^j \pmod{\Phi_d(t)}$)
     and the continuous map `Complex.cyclotomicLaurentMap d` ($g_d : \mathbb{T}^{\varphi(d)} \to \mathbb{C}$).
   - Proves $p^a \mid \Phi_d(\omega)$ and $\mathsf{G}(p^a, \omega) \subseteq g_d(\mathbb{T}^{\varphi(d)})$
     whenever $p$ is prime, $a > 0$, $\gcd(\omega, p^a) = 1$, and $d = \mathrm{ord}_{p^a}(\omega) \mid p - 1$
     (`Complex.gaussianPeriodSet_subset_range_cyclotomicLaurentMap`).
   - Proves the algebraic norm lower bound $p^a \le (\sum_j |u_j|)^{\varphi(d)}$ on nonzero dual
     lattice vectors (`Complex.prime_pow_le_sum_abs_pow_totient`) and combines Stone–Weierstrass
     trigonometric approximation on `UnitAddTorus` with character orthogonality to prove full
     Hausdorff convergence $\mathrm{dist}_H(\mathsf{G}(p^a, \omega), g_d(\mathbb{T}^{\varphi(d)})) \to 0$
     as $p^a \to \infty$ (`Complex.exists_threshold_hausdorffDist_gaussianPeriodSet_lt`,
     `Complex.tendsto_hausdorffDist_gaussianPeriodSet_zero`).
   - Evaluates the $d = 3$ filled deltoid $g_3(z_1, z_2) = z_1 + z_2 + (z_1 z_2)^{-1}$
     (`Complex.cyclotomicLaurentMap_three`) and verifies all three Figure 4 parameter sets
     $(3019, 239)$, $(13063, 1347)$, and $(9114361, 3082638)$.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2012.10015v1`, `GaussianFinal.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Intro, $\eta_{n, \omega, k}$ & $\gcd(n, k)$ rescaling (lines 146–152) | `Defs.lean`, `Examples.lean` | `Complex.gaussianPeriod`, `Complex.gaussianPeriod_mul_pow`, `Complex.gaussianPeriod_mul_divisor`, `Complex.gaussianPeriod_eq_mul_div_gcd`, `Complex.orderOf_div_orderOf_div_gcd_pos`, `Complex.isCoprime_div_gcd`, `Complex.gaussianPeriod_12_5_3_not_pos_nat_mul_4_5_3` |
| Plot set $\mathsf{G}(n, \omega) \subset \mathbb{C}$ (lines 157–161) | `Defs.lean` | `Complex.gaussianPeriodSet`, `Complex.gaussianPeriodSet_eq_range_int`, `Complex.isCompact_gaussianPeriodSet`, `Complex.isBounded_gaussianPeriodSet` |
| Modular coloring scheme $c \mid n$ (lines 182–186) | `Defs.lean` | `Complex.gaussianPeriodColorClass`, `Complex.IsColoringCompatible`, `Complex.isColoringCompatible_iff`, `Complex.colorEquiv`, `Complex.isColoringCompatible_iff_colorEquiv` |
| Example 1 (lines 189–191) | `Examples.lean` | `Complex.orderOf_two_zmod_27`, `Complex.card_orbitRel_quotient_zmod_27`, `Complex.three_not_mem_orbit_eighteen_zmod_27`, `Complex.gaussianPeriodSet_27_2`, `Complex.ncard_gaussianPeriodSet_27_2`, `Complex.color_eq_27_2_9`, `Complex.exists_two_color_compatible_27_2_9`, `Complex.ncard_image_color_27_2_9_le_two` |
| Galois correspondence & fixed-field period trace (lines 222–233) | `Galois.lean` | `Complex.cyclotomicZeta`, `Complex.cyclotomicGalGroupIso`, `Complex.cyclotomicGalGroupIso_apply_pow_sum`, `Complex.cyclotomic_galois_correspondence_fixedField`, `Complex.cyclotomic_galois_correspondence_fixingSubgroup`, `Complex.cyclotomicFixedFieldGalEquivQuotient`, `Complex.cyclotomicFixingSubgroupEquiv`, `Complex.gaussianPeriod_eq_sum_subgroup`, `Complex.gaussianPeriodAlg_mem_fixedField` |
| Rescaled single-colored sub-plot $\mathsf{G}(n/c, \omega)$ (lines 234–237) | `Defs.lean` | `Complex.smul_gaussianPeriodSet_subset`, `Complex.smul_gaussianPeriodSet_div_gcd_subset`, `Complex.smul_gaussianPeriodSet_subset_colorClass` |
| Example 2 (lines 238–241) | `Examples.lean` | `Complex.gaussianPeriod_12_5_three_mul`, `Complex.gaussianPeriodSet_4_5`, `Complex.two_mul_gaussianPeriodSet_4_5_subset`, `Complex.gaussianPeriodSet_12_5`, `Complex.color_eq_on_outer_diamond_12_5_3`, `Complex.exists_two_color_12_5_3`, `Complex.gaussianPeriodSet_3_5_subset`, `Complex.color_eq_on_G3_5_12_5_4`, `Complex.gaussianPeriodSet_12_5_eq_iUnion_rotations`, `Complex.exists_four_color_12_5_4` |
| Restriction to $\mathrm{Gal}(\mathbb{Q}(\zeta_c)/\mathbb{Q})$ & conjugation coloring (lines 243–244) | `Galois.lean` | `Complex.cyclotomicRestrictHom`, `Complex.cyclotomicRestrictHom_surjective`, `Complex.cyclotomicRestrictHom_eq_iff_modEq`, `Complex.color_eq_of_cyclotomicRestrictHom_eq`, `Complex.cyclotomicSubfieldAut_neg_one_eq_conj`, `Complex.color_eq_neg_of_conj_orbit` |
| Dihedral symmetry & Figure 3 (lines 247–276) | `Symmetry.lean` | `Complex.dihedralAct`, `Complex.HasDihedralSymmetry`, `Complex.hasDihedralSymmetry_iff`, `Complex.hasDihedralSymmetry_gaussianPeriodSet`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_29070_1189`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_70091_21792`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_255255_254` |
| Cyclotomic Laurent polynomial, filling out & Figure 4 (lines 279–314) | `Asymptotics.lean` | `Complex.cyclotomicRemCoeff`, `Complex.cyclotomic_rem_spec`, `Complex.cyclotomicLaurentMap`, `Complex.gaussianPeriodSet_subset_range_cyclotomicLaurentMap`, `Complex.exists_threshold_hausdorffDist_gaussianPeriodSet_lt`, `Complex.tendsto_hausdorffDist_gaussianPeriodSet_zero`, `Complex.cyclotomicLaurentMap_three`, `Complex.one_le_norm_typo_deltoid`, `Complex.gaussianPeriod_13_3_1_not_in_typo_deltoid`, `Complex.gaussianPeriodSet_3019_239_subset_deltoid`, `Complex.gaussianPeriodSet_13063_1347_subset_deltoid`, `Complex.gaussianPeriodSet_9114361_3082638_subset_deltoid` |
| Chinese Remainder Theorem factorization (lines 342–344) | `Defs.lean` | `Complex.orderOf_intCast_zmod_mul_of_coprime`, `Complex.gaussianPeriod_mul_of_coprime`, `Complex.gaussianPeriodSet_mul_of_coprime` |
