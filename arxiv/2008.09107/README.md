# Greedoids from Flames (`arXiv:2008.09107v1`)

Lean 4 formalization of Attila Joó, *Greedoids from flames*, `arXiv:2008.09107v1`.

## Formalization Notes

Paper: Attila Joó, *Greedoids from flames*, `arXiv:2008.09107v1` (https://arxiv.org/abs/2008.09107).

### 1. Boundary Case $x = \underline{0}$ for Continuous Strictly Increasing Curve Accessibility on $[0, 1]$

- **Source location**: Section 5 (`Outlook`), `main.tex`, lines 491–495 and Footnote 4:
  > "for every $x \in \mathcal{P}$ there is a continues [sic] strictly increasing\footnote{Strictly increasing is meant with respect to the coordinate-wise partial ordering of $\mathbb{R}_+^E$.} function $g : [0, 1] \to \mathcal{P}$ with $g(0) = \underline{0}$ and $g(1) = x$."
- **Observation**: By axiom `[PG1]`, every polygreedoid $\mathcal{P}$ satisfies $\underline{0} \in \mathcal{P}$. When $x = \underline{0}$, any curve $g : [0, 1] \to \mathcal{P}$ satisfying $g(0) = \underline{0}$ and $g(1) = \underline{0}$ has $g(0) = g(1)$, whereas $0 < 1$ in $[0, 1]$, so $g$ cannot be strictly increasing (`StrictMono`) on $[0, 1]$ with respect to the strict coordinate-wise partial order on $\mathbb{R}_+^E$.
- **Counterexample on a fractional-flame polygreedoid**: `Papers.arxiv_2008_09107.not_exists_strictMono_curve_zero_fractionalFlameSet` in `Papers/arxiv_2008_09107/Polygreedoid.lean` constructs a non-degenerate bounded fractional-flame polygreedoid `fractionalFlameSet threeMultiCap 0` on the rooted 3-vertex multigraph `ThreeMultiHom` (containing non-zero fractional flames as well as `0`), and proves that no strictly increasing function `g : Set.Icc (0 : ℝ) 1 → (Σ u v : Fin 3, ThreeMultiHom u v) → ℝ` into `fractionalFlameSet threeMultiCap 0` satisfies `g 0 = 0` and `g 1 = 0`.
- **Formalized resolutions**: `Papers/arxiv_2008_09107/Polygreedoid.lean` proves all three natural formulations of continuous polygreedoid accessibility:
  1. `IsPolygreedoid.exists_strictMono_curve`: for every $x \in \mathcal{P}$ with $x \neq 0$, there exists a continuous strictly increasing curve $g \in C([0, 1], E \to \mathbb{R})$ into $\mathcal{P}$ with $g(0) = 0$ and $g(1) = x$.
  2. `IsPolygreedoid.exists_strictMono_curve_norm`: for *every* $x \in \mathcal{P}$ (including $x = 0$), parameterized on the $L^1$-norm interval $[0, \sum_{e \in E} x(e)]$ (which reduces to $\{0\}$ when $x = 0$), there exists a continuous strictly increasing curve $g \in C([0, \sum_{e \in E} x(e)], E \to \mathbb{R})$ into $\mathcal{P}$ with $\sum_{e \in E} g(t)(e) = t$ for all $t$, $g(0) = 0$, and $g(\sum_{e \in E} x(e)) = x$.
  3. `IsPolygreedoid.exists_monotone_curve`: for *every* $x \in \mathcal{P}$, there exists a continuous monotone curve $g \in C([0, 1], E \to \mathbb{R})$ into $\mathcal{P}$ with $g(0) = 0$ and $g(1) = x$ that is strictly increasing whenever $x \neq 0$.

## Source & Attribution

- **Title**: *Greedoids from flames*
- **Author(s)**: Attila Joó
- **Copyright**: Copyright © 2020 Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.09107 (`arXiv:2008.09107v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, construction, lemma, theorem, corollary, and proof in `arXiv:2008.09107v1` (`main.tex`) is formalized in `namespace Papers.arxiv_2008_09107` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or conditional hypotheses:

- **Sections 1–3 (Discrete Flames, Local Edge-Gammoids, and Greedoids)**: Proves the characterization of $r$-flames via free local edge-gammoids, the coloop augmentation lemma (`key_lemma`, including the path-splitting and splicing argument of Figure 1), the greedoid structure on both unrestricted and root-zero $r$-flames (`flame_greedoid`, `flame_greedoid_rootZero`), the characterization of greedoid bases as maximal connectivity-preserving flames, and Lovász's large-flame theorem (`lovasz_large_flame`, `lovasz_large_flame_card_eq`).
- **Section 4 (Fractional Flames, Polygammoids, and Strongly Polynomial Algorithm)**: Formalizes directed $r \to v$ flows, flow-connectivity $\lambda_c(v)$, polygammoids $\mathcal{G}_c(v)$ and their polymatroid representation (`polygammoid_eq_polymatroid`), fractional flames, the fractional polygammoid augmentation lemma (`epsilon_lemma`), connectivity preservation under incoming-arc flow trimming (`side_key_lemma`, `keep_trim`), the fractional Lovász large-flame theorem with integrality preservation and explicit polynomial Edmonds–Karp `ShortestAugmentationStep` + `PathCycleDecomposition` step bounds (`exists_stronglyPoly_flameTrace`, `large_fractional_flame_alg`), and the corollary on deleting unused incoming edges of a maximal edge-disjoint path family (`unused_inArcs_deletion`).
- **Section 5 (Polygreedoids and Continuous Curve Accessibility)**: Formalizes polygreedoids (`[PG1]`, `[PG2]`, compactness), proves that bounded fractional flames and root-zero fractional flames form polygreedoids (`isPolygreedoid_fractionalFlameSet`, `isPolygreedoid_rootZeroFractionalFlameSet`), and proves continuous strictly increasing curve accessibility (`IsPolygreedoid.exists_strictMono_curve` for $x \neq \underline{0}$ on $[0, 1]$, `IsPolygreedoid.exists_strictMono_curve_norm` for all $x \in \mathcal{P}$ on $[0, \|x\|_1]$, and `IsPolygreedoid.exists_monotone_curve` for all $x \in \mathcal{P}$ on $[0, 1]$; see `## Formalization Notes` for the boundary case $x = \underline{0}$ on $[0, 1]$). Questions 5.1–5.3 in Section 5 are open research questions posed by the author rather than theorem statements.

## Module Architecture & Source Correspondence

| Module | Source section (`main.tex`) | Principal Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2008_09107/Defs.lean` | Secs. 3–5 definitions | `ContractHom`, `inSum`, `outSum`, `cutInSum`, `cutOutSum`, `IsDirectedFlow`, `flowAmount`, `flowConn`, `inRestriction`, `polygammoid`, `IsFractionalFlame`, `IsIntegralAssignment`, `trimInArcs`, `IsPolygreedoid`, `fractionalFlameSet`, `rootZeroFractionalFlameSet` |
| `Papers/arxiv_2008_09107/KeyLemma.lean` | Sec. 2 (L184–187), Sec. 3 | `isFlame_iff_localGammoid_eq_freeOn`, `key_lemma` |
| `Papers/arxiv_2008_09107/FlameGreedoid.lean` | Sec. 1, Sec. 3 (L292–311) | `flame_greedoid`, `flame_greedoid_rootZero`, `isGreedoidBase_rootZeroFlameFamily_iff_lovasz`, `isGreedoidBase_flameFamily_iff_lovasz`, `lovasz_large_flame`, `lovasz_large_flame_card_eq`, `threeMultiArcs_flame_witness` |
| `Papers/arxiv_2008_09107/FractionalFlow.lean` | Sec. 4 (L321–349, L372–375) | `flowAmount_eq_cutInSum_sub_cutOutSum`, `IsDirectedFlow.pathDecomposition`, `exists_isDirectedFlow_eq_flowConn`, `exists_isDirectedFlow_integral_eq_flowConn`, `isFractionalFlame_iff_flowConn_eq_inSum`, `isSubmodular_cutInSum`, `maxTightSetFlow`, `isTightSetFlow_maxTightSetFlow` |
| `Papers/arxiv_2008_09107/Polygammoid.lean` | Sec. 4 (L339–345, L368–369) | `polygammoid_down_closed`, `polygammoid_mono`, `mem_polygammoid_add_single_imp`, `polygammoidRank`, `isPolymatroidFn_polygammoidRank`, `polygammoid_eq_polymatroid` |
| `Papers/arxiv_2008_09107/EpsilonLemma.lean` | Sec. 4 (, L363–392) | `epsilon_lemma_forall_le`, `epsilon_lemma` |
| `Papers/arxiv_2008_09107/FractionalFlameAlg.lean` | Sec. 4 (, , , L352–449) | `side_key_lemma`, `IsTrimmingRun`, `keep_trim`, `shortestAugmentation_chain_length_le`, `StronglyPolyFlameTrace`, `exists_stronglyPoly_flameTrace`, `large_fractional_flame_alg`, `large_fractional_flame_alg_rootZero`, `unused_inArcs_deletion`, `threeMultiFracCap_witness`, `threeMultiIntCap_witness` |
| `Papers/arxiv_2008_09107/Polygreedoid.lean` | Sec. 5 (L477–495, Footnote 4) | `isPolygreedoid_fractionalFlameSet`, `isPolygreedoid_rootZeroFractionalFlameSet`, `IsPolygreedoid.exists_strictMono_curve_norm`, `IsPolygreedoid.exists_strictMono_curve`, `IsPolygreedoid.exists_monotone_curve`, `not_exists_strictMono_curve_zero_fractionalFlameSet`, `exists_strictMono_curve_fractionalFlameSet_witness` |
| `Papers/arxiv_2008_09107.lean` | Umbrella export | Publicly re-exports all modules above |
