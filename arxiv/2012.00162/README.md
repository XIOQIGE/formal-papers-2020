# A Note on Directional Lipschitz Continuity in the Euclidean Plane (`arXiv:2012.00162v1`)

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of David Hruška,
*A note on directional Lipschitz continuity in the Euclidean plane* (`arXiv:2012.00162v1`).

## Formalization Notes

None. Every formalizable definition, proposition, lemma, conjecture, and theorem in David Hruška,
*A note on directional Lipschitz continuity in the Euclidean plane* (`arXiv:2012.00162v1`,
*Real Anal. Exchange* 46(2): 441–450, 2021) holds as stated.

## Source & Attribution

- **Title**: A note on directional Lipschitz continuity in the Euclidean plane
- **Author**: David Hruška
- **Copyright**: Copyright © 2020 David Hruška (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: https://arxiv.org/abs/2012.00162 (`arXiv:2012.00162v1`); published in *Real Analysis
  Exchange* 46(2): 441–450 (2021), DOI: `10.14321/realanalexch.46.2.0441`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2012_00162/`,
  `Papers/arxiv_2012_00162.lean`, and the accompanying `README.md` files are an
  AI-generated formalization adapted from the source preprint `arXiv:2012.00162v1`, translating
  its mathematical definitions, statements, and proofs into Lean 4. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All formalizable definitions, propositions, lemmas, conjectures, and theorems in
`arXiv:2012.00162v1` are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or imported megatheorems:

1. **Positive result (Theorem 1 & Conjecture 1)**: For every function
   $f : \mathbb{R}^2 \to \mathbb{R}$, letting $E$ be the set of points $x \in \mathbb{R}^2$ at
   which $f$ is Lipschitz in residual many unit directions on $\mathbb{S}^1$, the subset
   $F = \{x \in E \mid f \text{ is not Lipschitz at } x \text{ relative to } E\}$ is
   $\sigma$-porous (`Papers.arxiv_2012_00162.isSigmaPorous_not_lipschitzRel_of_residual_directional`). This
   follows from Zajíček's sector lemma in $\mathbb{R}^d$ ($d \ge 2$,
   `Papers.arxiv_2012_00162.isSigmaPorous_setOf_lipschitzRel_sector_not_rel`), the Baire category theorem on
   $\mathbb{S}^1$, and planar line intersection. Combining Theorem 1 with the fact that every
   $\sigma$-porous subset of $\mathbb{R}^d$ has Lebesgue measure zero
   (`Papers.arxiv_2012_00162.volume_eq_zero_of_isSigmaPorous`) confirms Conjecture 7 of Ash and Catoiu
   (2017), stated as Conjecture 1 in the paper
   (`Papers.arxiv_2012_00162.volume_not_lipschitzRel_of_every_directional`).
2. **Negative result (Theorem 2)**: There exist subsets $Z, E \subseteq \mathbb{R}^2$ such that
   $|\mathbb{R}^2 \setminus E| = 0$ and the characteristic function $\chi_Z$ is differentiable in
   $\mathcal{H}^1$-almost every direction at each point of $E$, yet $\chi_Z$ is nowhere Lipschitz
   (and nowhere continuous) relative to $E$
   (`Papers.arxiv_2012_00162.exists_charFun_ae_dirDiff_nowhere_lipschitzRel`). The proof constructs an
   iterated hierarchy of dense, pairwise non-touching open disc families $\mathcal{D}_k$ inside
   open planar domains, combining the subtended-angle estimate $\theta < \pi r / \|y - x\|$
   (`Papers.arxiv_2012_00162.subtendedAngle_lt_pi_mul_div`) with the Borel--Cantelli lemma
   (`Papers.arxiv_2012_00162.measure_limsup_atTop_eq_zero_of_tsum_lt_top`).

## Module Structure

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| §1.1 Preliminaries & §2 Prop. 1 | `Papers/arxiv_2012_00162/Defs.lean` | Pointwise porosity, porosity, and $\sigma$-porosity (`IsPorousAt`, `IsPorous`, `IsSigmaPorous`); directional Lipschitz continuity and differentiability (`IsDirectionalLipschitzAt`, `IsResidualDirectionalLipschitzAt`, `IsAEDirectionalLipschitzAt`, `IsDirectionalDifferentiableAt`, `IsAEDirectionalDifferentiableAt`); relative Lipschitz continuity (`IsLipschitzAtRel`); open circular sectors (`circularSector`); Massera–Schäffer unit-vector inequality (`norm_div_norm_sub_div_norm_le`). |
| §1 Conj. 1, Thm. 1 & §2 Lem. 1 | `Papers/arxiv_2012_00162/PositiveResult.lean` | Zajíček's sector lemma in $\mathbb{R}^d$ ($d \ge 2$), planar sector Lipschitz continuity via Baire category on $\mathbb{S}^1$, Theorem 1, Lebesgue nullity of porous and $\sigma$-porous sets via Besicovitch density, and Ash–Catoiu's Conjecture 1. |
| §3 Prop. 2 & Prop. 3 | `Papers/arxiv_2012_00162/SubtendedAngle.lean` | Subtended directions and subtended $\mathcal{H}^1$-angle of an open planar disc (`subtendedDirections`, `subtendedAngle`), exact $2\arcsin(r/\|y - x\|)$ bound, strict Jordan bound $\theta < \pi r / \|y - x\|$, and the Borel–Cantelli lemma. |
| §3 Thm. 2 Step 1 | `Papers/arxiv_2012_00162/DiscPacking.lean` | Dense non-touching open disc packings (`DiscSystem`, `exists_discSystem`), enlarged closed disc systems (`enlargedBall`), finite total measure (`tsum_volume_enlargedBall_lt_top`), half-area bound (`volume_iUnion_ball_le_half`, `volume_diff_iUnion_pos`), and small-disc extraction (`exists_ball_subset_ball`). |
| §1 Thm. 2 & §3 Steps 2–3 | `Papers/arxiv_2012_00162/NegativeResult.lean` | Iterated disc families $\mathcal{D}_k$, alternating union $Z$, full-measure good set $E$ where $\chi_Z$ is differentiable in $\mathcal{H}^1$-almost every direction, and nowhere relative continuity/Lipschitzness of $\chi_Z$ on $E$. |
| Umbrella | `Papers/arxiv_2012_00162.lean` | Top-level re-export of all modules for `arXiv:2012.00162v1`. |
