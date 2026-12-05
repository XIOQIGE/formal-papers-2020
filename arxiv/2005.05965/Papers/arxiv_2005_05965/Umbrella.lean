module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Geng Sun,
   "Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
   Optimization with Noisy Data", arXiv:2005.05965v3, https://arxiv.org/abs/2005.05965. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2005_05965.GlobalConvergence
public import Papers.arxiv_2005_05965.NavigationAndTestProblems
public import Papers.arxiv_2005_05965.PenaltyAndFlow
public import Papers.arxiv_2005_05965.PtctrAlgorithm
public import Papers.arxiv_2005_05965.SVDAndBFGS

/-!
# Continuation Method with the Trusty Time-stepping Scheme (`arXiv:2005.05965v3`)

Public umbrella module exporting the Lean 4 formalization of Xin-long Luo, Jia-hui Lv, and
Geng Sun, *Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
Optimization with Noisy Data* (`arXiv:2005.05965v3`, `ptctr_bold.tex`).

## Exported modules

- `Papers.arxiv_2005_05965.PenaltyAndFlow`: Section 1 (Eqs. (1)–(7)), Section 2.1
  (Eqs. (8)–(17), Remarks 1–2), and Section 4.1 (Eqs. (80)–(81)).
- `Papers.arxiv_2005_05965.SVDAndBFGS`: Section 2.2 (Eqs. (23)–(27)), Section 2.4
  (Eqs. (31)–(38)), and Section 2.5 (Eqs. (39)–(40)).
- `Papers.arxiv_2005_05965.NavigationAndTestProblems`: Section 4.2 visual-inertial navigation
  localization (Eqs. (82)–(93), Figure 3) and Appendix A (Examples 1–10).
- `Papers.arxiv_2005_05965.PtctrAlgorithm`: Section 2.3 (Eqs. (28)–(30)), Algorithm 1, and
  Section 3 Lemma 1 (Eqs. (41)–(52)).
- `Papers.arxiv_2005_05965.GlobalConvergence`: Section 3 Lemma 2 (Eqs. (53)–(68)) and
  Theorem 1 (global first-order convergence `liminf_{k → ∞} ‖p_{g_k}‖ = 0`, Eqs. (69)–(79)).

## Axiom profile

All declarations in `Papers.arxiv_2005_05965` are proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no external axioms, and no
open-conjecture hypotheses.

## Formalization notes

See `Papers/arxiv_2005_05965/README.md` (`## Formalization Notes`) for documentation of five
statement clarifications, explicit regularity guards, and algorithmic conventions for
`arXiv:2005.05965v3`, including compiling counterexamples for Eq. (6) and the Cholesky
Cauchy–Schwarz equality step after Eq. (40).
-/

@[expose] public section

namespace Papers.arxiv_2005_05965

end Papers.arxiv_2005_05965
