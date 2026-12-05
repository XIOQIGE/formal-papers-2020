# Abundance of Matrices In Gaussian Integers

Lean 4 formalization of Aninda Chakraborty, *"Abundance of Matrices In Gaussian Integers"*, `arXiv:2010.10305v1` (https://arxiv.org/abs/2010.10305).

## Formalization Notes

The notes below record three mathematical boundary discrepancies in the compiled source `main.tex` of Aninda Chakraborty, *"Abundance of Matrices In Gaussian Integers"* (`arXiv:2010.10305v1`), where the presence of $0$ and additive inverses in $\mathbb{Z}[i]$ requires sharpened hypotheses compared to the positive-integer setting $\mathbb{N} = \mathbb{Z}_{>0}$ of Hindman, Leader, and Strauss (*Discrete Math.* **242** (2002), 115–144). Each item is accompanied by a compiling counterexample on the canonical carriers and a sharp proved repair under standard Lean axioms.

---

### 1. Theorem 2.6(a) (, `main.tex:341–350`) — Nonzero Coordinate Projections for $\mathrm{PS}^*$ and $\mathrm{central}^*$

- **Compiled statement (`main.tex:346–350`)**: For a $u \times v$ matrix $A$ over $\mathbb{Q}[i]$, $I = \{A\vec{z} : \vec{z} \in \mathbb{Z}[i]^v\} \cap \mathbb{Z}[i]^u$, and $C \subseteq \mathbb{Z}[i]$, part (a) states that if $I \neq \emptyset$ and $C$ is $\mathrm{IP}^*$, $\Delta^*$, $\mathrm{PS}^*$, or $\mathrm{central}^*$ in $\mathbb{Z}[i]$, then $I \cap C^u$ has the same property in $I$. The proof (`main.tex:362–366`) argues that each coordinate projection $\pi_i[I]$ is piecewise syndetic in $\mathbb{Z}[i]$ because $z \in \pi_i[I]$ implies $z\mathbb{Z}[i] \subseteq \pi_i[I]$.
- **Note**: Because $0 \in \mathbb{Z}[i]^v$, one always has $\vec{0} = A\vec{0} \in I$, so $I \neq \emptyset$ holds even when a row of $A$ is identically zero. When $\pi_i[I] = \{0\}$, $0 \cdot \mathbb{Z}[i] = \{0\}$ is not piecewise syndetic in $\mathbb{Z}[i]$. Taking $u = v = 1$, $A = (0)$, and $C = \mathbb{Z}[i] \setminus \{0\}$ gives $I = \{0\} \neq \emptyset$ while $C$ is both $\mathrm{PS}^*$ and $\mathrm{central}^*$ in $\mathbb{Z}[i]$, yet $I \cap C^1 = \emptyset$ is neither $\mathrm{PS}^*$ nor $\mathrm{central}^*$ in $I$. (By contrast, the $\mathrm{IP}^*$ and $\Delta^*$ cases of part (a) hold unconditionally as stated, since every $\mathrm{IP}^*$ or $\Delta^*$ subset of $\mathbb{Z}[i]$ contains $0$.)
- **Counterexample in Lean**: `Papers.arxiv_2010_10305.errata_theorem_1_5_psStar_centralStar_zero_matrix` (`Papers/arxiv_2010_10305/ImageAbundance.lean`).
- **Proved repair**: Assuming each coordinate projection contains a nonzero Gaussian integer ($\forall i \in \mathrm{Fin}\ u,\ \exists y \in I,\ y_i \neq 0$, or equivalently $\exists y \in I,\ \forall i,\ y_i \neq 0$), $\pi_i[I]$ contains a nonzero principal ideal of finite index in $\mathbb{Z}[i]$ and is therefore syndetic (`isAddSyndeticSet_coord_image_of_exists_ne_zero`), yielding both `imageCubeSubset_isPSStar` and `imageCubeSubset_isCentralStar` (`Papers/arxiv_2010_10305/ImageAbundance.lean`), alongside the unconditional `imageCubeSubset_isIPStar` and `imageCubeSubset_isSemigroupDeltaStar`.

---

### 2. Lemma 2.7(a,b) (, `main.tex:385–398`) — Nonzero Image Vector in $(\mathbb{Z}[i] \setminus \{0\})^u$

- **Compiled statement (`main.tex:392–398`)**: For a $u \times v$ matrix $A$ with entries in $\mathbb{Z}[i]$ and continuous extension $\tilde{\varphi} : \beta(\mathbb{Z}[i]^v) \to (\beta\mathbb{Z}[i])^u$ of $\varphi(\vec{x}) = A\vec{x}$, part (a) assumes $\exists \vec{z} \in \mathbb{Z}[i]^v,\ A\vec{z} \in \mathbb{Z}[i]^u$ to conclude $\tilde{\varphi}[\beta(\mathbb{Z}[i]^v)] \cap (K(\beta\mathbb{Z}[i]))^u \neq \emptyset$, and part (b) assumes $\forall \vec{z} \in \mathbb{Z}[i]^v,\ A\vec{z} \in \mathbb{Z}[i]^u$ to conclude $\tilde{\varphi}[K(\beta(\mathbb{Z}[i]^v))] \subseteq (K(\beta\mathbb{Z}[i]))^u$.
- **Note**: Because $A$ has entries in $\mathbb{Z}[i]$, $A\vec{z} \in \mathbb{Z}[i]^u$ holds automatically for every $\vec{z} \in \mathbb{Z}[i]^v$, including for $A = (0)$ ($u = v = 1$). For $A = (0)$, $\tilde{\varphi}$ is identically $\mathrm{pure}(0)$, whereas $\mathrm{pure}(0) \notin K(\beta\mathbb{Z}[i])$ since $\mathbb{Z}[i]$ is infinite and cancellative. In the proof (`main.tex:409–411`), De and Jana's Lemma 2.2 is applied to $y_i p$ for $\vec{y} = A\vec{z}$, which requires $y_i \neq 0$ for every $i$, i.e., $A\vec{z} \in (\mathbb{Z}[i] \setminus \{0\})^u$.
- **Counterexample in Lean**: `Papers.arxiv_2010_10305.errata_lemma_1_6_zero_matrix_counterexample` (`Papers/arxiv_2010_10305/StoneCechKernel.lean`).
- **Proved repair**: Under the condition $\exists \vec{z} \in \mathbb{Z}[i]^v,\ \forall i \in \mathrm{Fin}\ u,\ (A\vec{z})_i \neq 0$ (and in particular under the hypothesis $\forall \vec{z} \in (\mathbb{Z}[i] \setminus \{0\})^v,\ A\vec{z} \in (\mathbb{Z}[i] \setminus \{0\})^u$ used downstream in `main.tex:516–517`), both conclusions hold: `range_tildePhi_inter_minimalIdeal_nonempty`, `image_minimalIdeal_tildePhi_subset`, and `image_minimalIdeal_tildePhi_subset_of_maps_nonzero` (`Papers/arxiv_2010_10305/StoneCechKernel.lean`).

---

### 3. Theorem 2.8 (, `main.tex:422–430`) — Positivity Hypothesis on $\mathbb{Z}[i]^v$ and Zero Exclusion in $\mathrm{IP}^*$ / $\Delta^*$ Preimages

- **Compiled statement (`main.tex:422–430`)**: Let $A$ be a $u \times v$ matrix over $\mathbb{Q}[i]$ such that for all $\vec{z} \in \mathbb{Z}[i]^v$, every entry of $A\vec{z}$ has both positive real and imaginary parts. If $C \subseteq \mathbb{Z}[i]$ is $\mathrm{IP}^*$, $\Delta^*$, or $\mathrm{central}^*$ in $\mathbb{Z}[i]$, then $W = \{\vec{z} \in (\mathbb{Z}[i] \setminus \{0\})^v : A\vec{z} \in C^u\}$ has the same property in $\mathbb{Z}[i]^v$.
- **Note**:
  1. For $u \ge 1$, no matrix $A$ over $\mathbb{Q}[i]$ satisfies the stated positivity condition on $\mathbb{Z}[i]^v$ because $A\vec{0} = \vec{0}$ has zero real and imaginary parts (and for $v \ge 1$, even on $(\mathbb{Z}[i] \setminus \{0\})^v$, $A(-\vec{z}) = -A\vec{z}$ negates both real and imaginary parts).
  2. For $v \ge 1$, the set $W \subseteq (\mathbb{Z}[i] \setminus \{0\})^v$ excludes $\vec{0}$, whereas in the additive group $\mathbb{Z}[i]^v$ the singleton $\{\vec{0}\}$ is both an $\mathrm{IP}$ set and a semigroup $\Delta$-set (equivalently, $\mathrm{pure}(\vec{0})$ is an idempotent in $\beta(\mathbb{Z}[i]^v)$), so $W$ is never $\mathrm{IP}^*$ or $\Delta^*$ in $\mathbb{Z}[i]^v$ even for $C = \mathbb{Z}[i]$.
- **Counterexamples in Lean**: `Papers.arxiv_2010_10305.errata_theorem_1_7_no_positive_matrix_exists`, `Papers.arxiv_2010_10305.errata_theorem_1_7_nonzeroPreimage_not_ipStar_deltaStar`, and `Papers.arxiv_2010_10305.not_nonzeroPreimageSet_isCentralStar_zero` (`Papers/arxiv_2010_10305/PreimageAbundance.lean`).
- **Proved repairs (`Papers/arxiv_2010_10305/PreimageAbundance.lean`)**:
  1. For $\mathrm{central}^*$ in $\mathbb{Z}[i]^v$: for every matrix $A$ over $\mathbb{Q}[i]$ with no zero row ($\forall i,\ \exists j,\ A_{i,j} \neq 0$), $W = \{\vec{z} \in (\mathbb{Z}[i] \setminus \{0\})^v : A\vec{z} \in C^u\}$ is $\mathrm{central}^*$ in $\mathbb{Z}[i]^v$ whenever $C$ is $\mathrm{central}^*$ in $\mathbb{Z}[i]$ (`nonzeroPreimageSet_isCentralStar`).
  2. For $\mathrm{IP}^*$ and $\Delta^*$ in $\mathbb{Z}[i]^v$: for every matrix $A$ over $\mathbb{Q}[i]$, the full preimage $W_0 = \{\vec{z} \in \mathbb{Z}[i]^v : A\vec{z} \in C^u\}$ in $\mathbb{Z}[i]^v$ preserves $\mathrm{IP}^*$ (`fullPreimageSet_isIPStar`) and $\Delta^*$ (`fullPreimageSet_isSemigroupDeltaStar`, proved via denominator clearing and Infinite Ramsey's Theorem).
  3. On the positive Gaussian quadrant semigroup `PositiveGaussianInt` ($P = \{z \in \mathbb{Z}[i] : 0 < \mathrm{Re}(z) \land 0 < \mathrm{Im}(z)\}$), where the positivity condition is genuinely satisfiable (characterized by `positiveQuadrant_matrix_iff`) and strict Gaussian norm growth holds (`PositiveGaussianInt.norm_lt_add`), preimages preserve $\mathrm{IP}^*$, $\Delta^*$, and $\mathrm{central}^*$ (`positivePreimage_isIPStar`, `positivePreimage_isSemigroupDeltaStar`, `positivePreimage_isCentralStar`).

## Source & Attribution

- **Title**: *Abundance of Matrices In Gaussian Integers*
- **Author(s)**: Aninda Chakraborty
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2010.10305 (`arXiv:2010.10305v1`); arXiv math.CO (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, and theorem in `main.tex` (`arXiv:2010.10305v1`), together with the cited results of De and Jana (*INTEGERS* **17** (2017), `#A59`), Bergelson and Hindman (*J. Combin. Theory Ser. A* **93**(1) (2001), 18–36), and Hindman and Strauss (*Algebra in the Stone-Čech Compactification*, 2nd ed., 2012), is formalized inside `namespace Papers.arxiv_2010_10305` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external theorem axioms or conditional conjecture hypotheses.

Three statement boundary discrepancies arising where $0 \in \mathbb{Z}[i]$ differs from $\mathbb{N} = \mathbb{Z}_{>0}$ in Hindman, Leader, and Strauss (*Discrete Math.* **242** (2002), 115–144) are documented with compiling counterexamples and sharp proved repairs in `## Formalization Notes`.

## Module Overview

| Module | Source Items (`main.tex`) | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2010_10305/Defs.lean` | Def. 1.1 (`L71–78`), Def. 2.1 (`L169–199`), Def. 2.2 (`L200–214`), Lem. 2.3 /  (`L220–244`) | `GaussianInt` primes $p \equiv 3 \pmod{4}$ and finite quotients; matrix evaluation over `FractionRing GaussianInt` and denominator clearing; image partition regularity on commutative monoids and over $\mathbb{Q}[i]$; semigroup $\Delta$-sets and dual families ($\mathrm{central}^*$, $\mathrm{PS}^*$, $\mathrm{IP}^*$, $\mathrm{syndetic}^* = \text{thick}$, $\Delta^*$); all eight Stone-Čech ultrafilter characterizations (a)–(h). |
| `Papers/arxiv_2010_10305/StoneCechKernel.lean` | Citations to `[DJ]` Lem. 2.1–2.3, `[HS]` Thm. 1.65 & 2.23, Lem. 2.7 /  (`L385–421`) | Minimal-ideal restriction and surjective lifting in compact right-topological semigroups; product identity $K((\beta\mathbb{Z}[i])^u) = (K(\beta\mathbb{Z}[i]))^u$; divisibility in idempotent ultrafilters and dilation invariance of $K(\beta\mathbb{Z}[i])$; continuous homomorphism extension $\tilde{\varphi}$ and minimal-ideal mapping properties (plus zero-matrix counterexample). |
| `Papers/arxiv_2010_10305/CentralPreservation.lean` | Citations to `[DJ]` Thm. 3.1(h) & Lem. 2.3, Thm. 2.10 (`L530–550`) | Necessity of Rado's columns condition over $\mathbb{Q}[i]$ via $(p)$-adic leading-digit colorings; first-entries echelon factorization; inductive Hales-Jewett and Hindman $\mathrm{FS}$ proof that image partition regular matrices over $\mathbb{Q}[i]$ preserve central sets with arbitrarily large norm solutions; thick preimage preservation (`thick_preimage_of_isIPRGaussian`). |
| `Papers/arxiv_2010_10305/UnitVectorCharacterization.lean` | Lem. 1.2 (`L111–160`), Lem. 2.4 /  (`L253–305`), Thm. 2.5 (`L308–324`) | Minimal-ideal characterizations of $\exists \vec{s} \in \mathbb{Q}[i]^v, A\vec{s} = \vec{1}$ (both unrestricted and nonzero-entry forms) and piecewise-syndetic characterization of $\exists \vec{z} \in \mathbb{Z}[i]^v, A\vec{z} = \vec{1}$ via Smith normal form over $\mathbb{Z}[i]$, with arithmetic-progression, $(2)$, and Schur separation witnesses. |
| `Papers/arxiv_2010_10305/ImageAbundance.lean` | Thm. 2.6 /  (`L341–378`) | Preservation of $\mathrm{IP}^*$, $\Delta^*$, $\mathrm{PS}^*$, and $\mathrm{central}^*$ (part (a)) and of thick, piecewise syndetic, and central sets when $\vec{1} \in I$ (part (b)) for $I \cap C^u$ inside $I = \{A\vec{z} : \vec{z} \in \mathbb{Z}[i]^v\} \cap \mathbb{Z}[i]^u$, plus the zero-matrix counterexample for unguarded $\mathrm{PS}^*$ and $\mathrm{central}^*$. |
| `Papers/arxiv_2010_10305/PreimageAbundance.lean` | Thm. 2.8 /  (`L422–510`), Thm. 2.9 (`L514–529`) | Dilation invariance of $\mathrm{IP}^*$, $\Delta^*$, and $\mathrm{central}^*$ in $\mathbb{Z}[i]$; counterexamples and adjusted formulations for preimage preservation on $\mathbb{Z}[i]^v$ and on the positive Gaussian quadrant semigroup `PositiveGaussianInt`; $\mathrm{PS}^*$ preimage preservation under integer matrices. |
| `Papers/arxiv_2010_10305.lean` | Umbrella | Re-exports the full formalization under `Papers.arxiv_2010_10305`. |
