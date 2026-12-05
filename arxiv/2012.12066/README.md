# On Approximately Convex and Affine Functions

Formalization in Lean 4 of Angshuman R. Goswami and Zsolt Páles, *On approximately convex and affine functions* (`arXiv:2012.12066v1`, 2020-12-22).

## Formalization Notes

Source: Angshuman R. Goswami and Zsolt Páles, *On approximately convex and affine functions*, `arXiv:2012.12066v1` (submitted 2020-12-22), `main.tex` (compiled text strictly preceding `\end{document}`).

---

### 1. Section 3, Proposition 3.4 (`main.tex` lines 476 and 488): Statement/Proof Mismatch and Omitted Factor of $2$

#### Note

- **Line 476 (statement of Proposition 3.4)**: The printed statement repeats the hypotheses and conclusion of Proposition 3.3 ("... and $\varphi : I \to \mathbb{R}$ be a $\Phi$-slope function for $f$. Then $\varphi$ is $\Phi^*$-monotone"), whereas the preceding summary sentence (line 454) and the proof of Proposition 3.4 (lines 478–491) treat an **absolute** $\Phi$-slope function (`Papers.arxiv_2012_12066.IsAbsPhiSlopeOn`) and deduce that $\varphi$ is **$\Phi^*$-Hölder** (`Papers.arxiv_2012_12066.IsPhiHolderOn`).
  - While the literal printed statement (yielding $\Phi^*$-monotonicity) holds by Proposition 3.3 (`Papers.arxiv_2012_12066.IsPhiSlopeOn.isPhiMonotoneOn_phiStar`, since every $\Phi$-affine function is $\Phi$-convex), strengthening its conclusion to $\Phi^*$-Hölder continuity without strengthening the hypothesis to an *absolute* $\Phi$-slope function does not hold in general.
- **Line 488 (proof of Proposition 3.4)**: The displayed inequality writes
  $$|(y-x)(\varphi(x)-\varphi(y))| \le |f(x)-f(y)-(x-y)\varphi(x)| + |f(y)-f(x)-(y-x)\varphi(y)| \le \Phi(|y-x|),$$
  omitting the factor of $2$ on the right-hand side ($2\Phi(|y-x|)$ is needed, which matches the factor $2$ in $\Phi^*(t) = 2\Phi(t)/t$ at line 459).

#### Compiling Lean Counterexamples

- [`Papers.arxiv_2012_12066.not_isPhiHolderOn_phiStar_of_isPhiSlopeOn_counterexample`](Papers/arxiv_2012_12066/Errata.lean) exhibits the nonempty open convex interval $I = (0, 1)$, the nondecreasing error function $\Phi(t) = \mathbf{1}_{(0, \infty)}(t) \in \mathscr{E}_0(I)$, the $\Phi$-affine function $f = 0$, and the $\Phi$-slope function $\varphi(u) = 10 \cdot \mathbf{1}_{\{9/10\}}(u)$, showing $\varphi$ fails to be $\Phi^*$-Hölder at $x = 1/2, y = 9/10$ ($10 > 5 = \Phi^*(2/5)$).
- [`Papers.arxiv_2012_12066.prp2_proof_step_missing_two_counterexample`](Papers/arxiv_2012_12066/Errata.lean) exhibits $I = (-1, 2)$, $\Phi(t) = t^2$, $f(x) = x^2$, and the absolute $\Phi$-slope function $\varphi(u) = 2u$, where the triangle-inequality sum at $x = 0, y = 1$ equals $2 > 1 = \Phi(|1 - 0|)$.

#### Repaired Formalization

- [`Papers.arxiv_2012_12066.IsAbsPhiSlopeOn.isPhiHolderOn_phiStar`](Papers/arxiv_2012_12066/Characterizations.lean) and [`Papers.arxiv_2012_12066.IsPhiAffineOn.exists_isAbsPhiSlopeOn_and_isPhiHolderOn_phiStar`](Papers/arxiv_2012_12066/Characterizations.lean) formalize the intended $\Phi^*$-Hölder conclusion for absolute $\Phi$-slope functions using the corrected bound $2\Phi(|x - y|)$.

---

### 2. Section 5, Lemma 5.2 (`main.tex` lines 773, 777, and 783): Bounded-Interval Domain Mismatch on $I - I$

#### Note

- Lemma 5.2 states: "Let $\Phi \in \mathscr{E}_0(I)$ be increasing and subadditive. Then $\Psi(u) := -\Phi(|u|)$ is $\Phi$-convex on $J := I - I$."
- Under the paper's standing assumptions, $I$ is an arbitrary nonempty open real interval of length $\ell(I) \in (0, \infty]$ and $\Phi \in \mathscr{E}_0(I)$ has domain $[0, \ell(I))$. When $I$ is bounded ($\ell(I) < \infty$), the difference interval $J = I - I$ has length $2\ell(I)$, so for arbitrary $x, y \in J$ and $t \in [0, 1]$, the error-function arguments $(1-t)|x-y|$ and $t|x-y|$ can lie in $[\ell(I), 2\ell(I))$ outside $[0, \ell(I))$. Consequently, if $\Phi$ is only prescribed to be nondecreasing and subadditive on $[0, \ell(I))$ and extended arbitrarily beyond $\ell(I)$, global $\Phi$-convexity of $u \mapsto -\Phi(|u|)$ on $I - I$ can fail.
- Furthermore, in lines 777 and 783 of the proof, even when $|x - y| < \ell(I)$, the intermediate argument $|tx + (1-t)y| + (1-t)|x-y|$ can still exceed $\ell(I)$.

#### Compiling Lean Counterexamples

- [`Papers.arxiv_2012_12066.not_isPhiConvexOn_neg_comp_abs_Ioo_counterexample`](Papers/arxiv_2012_12066/Envelope.lean) exhibits $I = (-1, 2)$ ($\ell(I) = 3$) and $\Phi(t) = t \cdot \mathbf{1}_{[0, 3)}(t) \in \mathscr{E}_0(I)$ (nondecreasing and subadditive on $[0, 3)$), where $u \mapsto -\Phi(|u|)$ fails $\Phi$-convexity on $I - I = (-3, 3)$ at $x = -2, y = 2, t = 1/4$ (since $(1-t)|x-y| = 3 \notin [0, 3)$).
- [`Papers.arxiv_2012_12066.lemCCC_intermediate_sum_exits_errorDom`](Papers/arxiv_2012_12066/Errata.lean) exhibits $x = 1, y = -3/2 \in (-1, 2) - (-1, 2)$ and $t = 1/10$ with $|x - y| = 5/2 \in [0, 3)$, where $|tx + (1-t)y| + |(1-t)(x-y)| = 7/2 \notin [0, 3)$.

#### Repaired Formalization

- [`Papers.arxiv_2012_12066.isLocalPhiConvexOn_neg_comp_abs`](Papers/arxiv_2012_12066/Envelope.lean) proves local-difference $\Phi$-convexity `Papers.arxiv_2012_12066.IsLocalPhiConvexOn Φ I (I - I) (fun u ↦ -Φ |u|)` (restricting pairs $x, y \in I - I$ to $|x - y| \in [0, \ell(I))$) for **every** nonempty open interval $I$ using only nondecreasingness and subadditivity on $[0, \ell(I))$ (bypassing $|tx + (1-t)y| + (1-t)|x-y| \ge \ell(I)$ via a direct `errorDom` subadditivity transfer). This local condition suffices verbatim for Theorem 5.3, Corollary 5.4, Theorem 5.5, and Corollary 5.6.
- [`Papers.arxiv_2012_12066.isPhiConvexOn_neg_comp_abs`](Papers/arxiv_2012_12066/Envelope.lean) proves global $\Phi$-convexity on $I - I$ under nondecreasingness and subadditivity on $[0, 2\ell(I)) = \mathrm{errorDom}(I - I)$ (matching the unbounded specialization [`Papers.arxiv_2012_12066.isPhiConvexOn_neg_powerErrorFun_abs`](Papers/arxiv_2012_12066/Envelope.lean) on $\mathbb{R}$).

---

### 3. Section 5, Theorem 5.5 (`main.tex` line 869): Proof Invocation of Theorem 5.3

#### Note

- In the converse proof of Theorem 5.5 (line 869), from the two-point inequality Equation (30) the text deduces $g \le \underline{C}_\Phi(f)$ and invokes Theorem 5.3 to conclude that $\underline{C}_\Phi(f)$ is $\Phi$-convex.
- However, Theorem 5.3 assumes that $f$ admits a **$\Phi$-convex** minorant, whereas in Theorem 5.5 the lower function $g$ need not itself be $\Phi$-convex (and indeed the proof is establishing the existence of a $\Phi$-convex separator between $g$ and $f$).

#### Compiling Lean Witness

- [`Papers.arxiv_2012_12066.not_isPhiConvexOn_sandwich_lower_witness`](Papers/arxiv_2012_12066/Errata.lean) constructs on $I = (-1, 2)$ with $\Phi = \Phi_{1/2}$ a pair $(g, f)$ satisfying Equation (30) (and hence $g \le \underline{C}_\Phi(f)$ everywhere on $I$) for which $g$ itself is not $\Phi$-convex on $I$.

#### Repaired Formalization

- [`Papers.arxiv_2012_12066.isPhiConvexOn_lowerPhiConvexEnvelopeReal_of_ne_bot`](Papers/arxiv_2012_12066/Envelope.lean) isolates that the slope argument in Theorem 5.3 requires only pointwise finiteness (`lowerPhiConvexEnvelope Φ I f u ≠ ⊥` for all $u \in I$), which follows directly from $g \le \underline{C}_\Phi(f)$ for an arbitrary real minorant $g$. This yields the full statement of Theorem 5.5 in [`Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_of_ineq_of_isLocalPhiConvexOn`](Papers/arxiv_2012_12066/Envelope.lean) and [`Papers.arxiv_2012_12066.exists_between_isPhiConvexOn_of_ineq`](Papers/arxiv_2012_12066/Envelope.lean).

## Source & Attribution

- **Title**: On approximately convex and affine functions
- **Authors**: Angshuman R. Goswami and Zsolt Páles
- **Copyright**: Copyright © 2020 Angshuman R. Goswami and Zsolt Páles (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2012.12066v1](https://arxiv.org/abs/2012.12066v1) (`arXiv:2012.12066v1`, submitted 2020-12-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2012_12066.lean` and `Papers/arxiv_2012_12066/*.lean`), and `README.md` are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All 28 numbered definitions, propositions, lemmas, theorems, and corollaries in the compiled preprint (`main.tex`, Sections 2–5, stopping at `\end{document}`) are formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. Uncompiled draft material appearing after `\end{document}` in `main.tex` is excluded.
- **Source discrepancies**: Three compiled statement/proof-step discrepancies (in Section 3 Proposition 3.4, Section 5 Lemma 5.2 on bounded intervals, and Section 5 Theorem 5.5's proof reference) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2012_12066/Errata.lean).

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2012_12066.lean`](Papers/arxiv_2012_12066/) | Root umbrella | Re-exports all paper modules (`Defs`, `Basic`, `Characterizations`, `OptimalError`, `Envelope`, `Errata`). |
| [`Defs.lean`](Papers/arxiv_2012_12066/Defs.lean) | Sections 2–5 | Core definitions (`Papers.arxiv_2012_12066.errorDom`, `Papers.arxiv_2012_12066.interiorErrorDom`, `Papers.arxiv_2012_12066.IsErrorFun`, `Papers.arxiv_2012_12066.IsZeroErrorFun`, `Papers.arxiv_2012_12066.SubadditiveOn`, `Papers.arxiv_2012_12066.IsSublinear`, `Papers.arxiv_2012_12066.powerErrorFun`, `Papers.arxiv_2012_12066.IsPhiMonotoneOn`, `Papers.arxiv_2012_12066.IsPhiHolderOn`, `Papers.arxiv_2012_12066.IsPhiConvexOn`, `Papers.arxiv_2012_12066.IsPhiAffineOn`, `Papers.arxiv_2012_12066.IsPhiSlopeOn`, `Papers.arxiv_2012_12066.IsAbsPhiSlopeOn`, `Papers.arxiv_2012_12066.phiStar`, `Papers.arxiv_2012_12066.HasPropertyGamma`, `Papers.arxiv_2012_12066.gammaTransform`, `Papers.arxiv_2012_12066.gammaIter`, `Papers.arxiv_2012_12066.gammaEnvelope`, `Papers.arxiv_2012_12066.lowerPhiConvexEnvelope`, `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeReal`, `Papers.arxiv_2012_12066.lowerPhiConvexEnvelopeIter`, `Papers.arxiv_2012_12066.IsLocalPhiConvexOn`) and benchmark witnesses. |
| [`Basic.lean`](Papers/arxiv_2012_12066/Basic.lean) | Section 2 | Linear/cone closure, inclusion/intersection identities with $\mathscr{H}_\Phi(I)$, pointwise extrema, $\limsup$, pointwise limits, and composition with monotone sublinear functions (Propositions 2.1–2.3, Corollary 2.4, Proposition 2.5, Corollary 2.6, Proposition 2.7, Theorem 2.8). |
| [`Characterizations.lean`](Papers/arxiv_2012_12066/Characterizations.lean) | Section 3 | Four-way characterizations of $\Phi$-convex and $\Phi$-affine functions via secant inequalities, slope functions, and Jensen finite convex combinations, plus $\Phi^*$-monotonicity and $\Phi^*$-Hölder regularity of slopes (Theorems 3.1–3.2, Propositions 3.3–3.4). |
| [`OptimalError.lean`](Papers/arxiv_2012_12066/OptimalError.lean) | Section 4 | Subadditivity vs. property $\Gamma$, characterizations via $\sqrt{\Phi}$ and $\Phi(t)/t$, power error functions ($p \le 2$), multivariate telescoping inequality, cone/sup/chain-inf/limsup closure, iterative $\Gamma$-envelope convergence, vanishing criterion, invariance of $\mathscr{C}_\Phi(I)$ and $\mathscr{A}_\Phi(I)$ under $\Phi \mapsto \Phi^\Gamma$, and superquadratic rigidity (Theorem 4.1, Corollary 4.2, Propositions 4.3–4.4, Theorems 4.5–4.6, Corollary 4.7, Theorem 4.8, Corollary 4.9). |
| [`Envelope.lean`](Papers/arxiv_2012_12066/Envelope.lean) | Section 5 | Monotonicity, concavity, and fixed-point characterization of $\underline{C}_\Phi$, auxiliary $\Phi$-convexity of $u \mapsto -\Phi(|u|)$, one-step and iterative $\Phi$-convex envelopes, and sandwich separation (Theorem 5.1, Lemma 5.2, Theorem 5.3, Corollary 5.4, Theorem 5.5, Corollary 5.6, Theorem 5.7). |
| [`Errata.lean`](Papers/arxiv_2012_12066/Errata.lean) | Sections 3, 5 | Compiling counterexamples and witnesses on genuine open-interval carriers supporting `## Formalization Notes`. |
