# Examples on the Sharpness of an Inequality about Multiplicities over Hyperfields

Lean 4 formalization of `arXiv:2010.09492v1` inside `namespace Papers.arxiv_2010_09492`.

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips encountered while
formalizing Ziqi Liu, *"Examples on the sharpness of an inequality about multiplicities over
hyperfields"*, `arXiv:2010.09492v1` (`main.tex`). Each item below
cites the exact compiled source location together with both a compiling counterexample to the
literal printed text and the corresponding amended statement in
`namespace Papers.arxiv_2010_09492`.

1. **Proposition 1.2.3 (`main.tex`, lines 211–213) — Degree of
   polynomial hypermultiplication and equal-degree cancellation in polynomial hyperaddition**
   - **Printed statement**: For `p(T) = c_n T^n + ⋯ + c_0` and `q(T) = d_m T^m + ⋯ + d_0` with
     `n ≥ m` (where `c_n ≠ 0` and `d_m ≠ 0` by Definition 1.2.1, line 198), item (1) writes
     `p ⊡ q = e_{mn} T^{mn} + ⋯ + e_1 T + e_0`, and item (2) writes
     `p ⊞ q = e_n T^n + ⋯ + e_1 T + e_0` as subsets of `Poly(𝔽)` for all `n ≥ m`.
   - **Note**: In item (1), the degree of a product of polynomials of degrees `n` and `m` is
     `n + m` rather than `m n` (for `m = n = 1`, `m + n = 2 ≠ 1`). In item (2), when `n = m` and
     `d_n = -c_n` over a classical field `𝔽`, the top coefficient set `c_n ⊞ d_n = {0}` contains no
     nonzero element, so `p ⊞ q` contains no polynomial satisfying Definition 1.2.1 (`e_n ≠ 0`) and
     is empty unless lower-degree cancellations or strict inequality `n > m` are distinguished.
   - **Counterexample and formalization**: `HyperPoly.prop_1_2_3_deg_mul_counterexample` (`Valuations.lean`)
     exhibits `p(T) = q(T) = T` over `DiscreteHyper ℝ` (`deg p = deg q = 1`), where every element of
     `p ⊡ q` has degree `2 ≠ 1 · 1`; `HyperPoly.prop_1_2_3_hadd_empty_counterexample`
     (`Valuations.lean`) exhibits `p(T) = T` and `q(T) = -T` over `DiscreteHyper ℝ`, where
     `p ⊞ q = ∅`. Polynomial hypermultiplication is formalized with degree `p.deg + q.deg` in
     `HyperPoly.hmul` (`Multiplicity.lean`) and proved always nonempty in `HyperPoly.hmul_nonempty`
     (`Valuations.lean`), while `HyperPoly.hadd_nonempty_of_lt` (`Valuations.lean`) proves `p ⊞ q`
     is nonempty whenever `q.deg < p.deg`.

2. **Example 1.2.9(2) (`main.tex`, lines 254–257) — Coefficients of
   the complex lift `q(T)` and codomain typo**
   - **Printed statement**: Line 254 considers `q(T) = T^3 + 2T - 3` over `ℂ` and states that its
     corresponding polynomial under `g : ℂ → ℝ` (printing `ℝ` for the Viro hyperfield `𝕍`, citing
     Example 1.1.15, `z ↦ |z|`) is `q̄(T) = T^3 + 4T + 5`.
   - **Note**: In addition to the codomain typographical slip `g : ℂ → ℝ` for `g : ℂ → 𝕍`,
     because `|2| = 2` and `|-3| = 3`, the polynomial `T^3 + 2T - 3` pushes forward to
     `T^3 + 2T + 3`, not `T^3 + 4T + 5`.
   - **Counterexample and formalization**: `HyperPoly.example_1_2_9_part2_erratum_counterexample`
     (`CorrespondingPoly.lean`) proves `¬ IsCorrespondingPoly complexViroHom q̄ (T^3 + 2T - 3)`.
     Replacing the lift by `q(T) = T^3 + 4T + 5 ∈ ℂ[T]` preserves every computation in lines
     255–262 (`IsCorrespondingPoly complexViroHom q̄ q`, `mult_2(q̄) = 2`, and
     `∑_{|a|=2} mult_a(q) = 0`), proved in `HyperPoly.example_1_2_9_part2`
     (`CorrespondingPoly.lean`).

3. **Proposition 2.1.3 (`main.tex`, line 311) — Subscript typo
   `c_n` for `c_0`**
   - **Printed statement**: For `p(T) = T^n + c_{n-1} T^{n-1} + ⋯ + c_1 T + c_0` over `𝔽`, if
     `mult_a(p) = n`, then `c_n = (-a)^n`.
   - **Note**: Because `p` is monic of degree `n`, its leading coefficient is `c_n = 1`; the
     intended conclusion — matching the proof on lines 315 and 323 (`c_0 = -a d_0 = (-a)^n`) — is
     the constant-term identity `c_0 = (-a)^n`.
   - **Counterexample and formalization**: `HyperPoly.prop_2_1_3_erratum_counterexample` (`Inequality.lean`)
     shows on `p(T) = T - 2` (`n = 1`, `a = 2`) over `DiscreteHyper ℝ` that `mult_2(p) = 1` while
     `p.coeff 1 = 1 ≠ -2`. The amended constant-term theorem `p.coeff 0 = (-a) ^ n` is proved in
     `HyperPoly.coeff_zero_of_mult_eq_deg` (`Inequality.lean`).

4. **Remark 2.4.2 (following Proposition 2.4.1; `main.tex`, lines 612–614) —
   Terminal versus initial object**
   - **Printed statement**: After constructing `f : 𝔽 → 𝕂` sending `0 ↦ 0` and nonzero elements to
     `1` for every hyperfield `𝔽`, the remark states that `𝕂` is an "initial object" in categories
     of hyperfields.
   - **Note**: Existence and uniqueness of a morphism *from* every object `𝔽` *into* `𝕂` is
     the universal property of a **terminal** (final) object, not an initial object; in general
     there is no hyperfield homomorphism out of `𝕂` (for example into `𝕊`, where `0 ∈ 1 ⊞_𝕂 1`
     would force `0 ∈ f(1) ⊞_𝕊 f(1) = {1}`).
   - **Counterexample and formalization**: `isEmpty_hyperfieldHom_krasnerTwo_sign` (`PhaseAndKrasner.lean`)
     proves `IsEmpty (HyperfieldHom KrasnerTwo SignHyperfield)`, while `krasnerTwoHom_unique` and
     `existsUnique_hyperfieldHom_krasnerTwo` (`PhaseAndKrasner.lean`) establish unique existence of
     `𝔽 → 𝕂` for every Krasner hyperfield `𝔽`.

5. **Example 3.1.2 (`main.tex`, line 643) — Sign-change count of
   `T^7 - T^5 - T^4 + T^2 - 1`**
   - **Printed statement**: States that `p(T) = T^7 - T^5 - T^4 + T^2 - 1` over `𝕊` satisfies
     `σ(p) = 2`.
   - **Note**: Under Definition 3.1.1 (lines 639–640), the nonzero coefficients
     `(c_7, c_5, c_4, c_2, c_0) = (1, -1, -1, 1, -1)` exhibit sign changes at the three lower
     indices `k = 0` (`c_0 = -1, c_2 = 1`), `k = 2` (`c_2 = 1, c_4 = -1`), and `k = 5`
     (`c_5 = -1, c_7 = 1`), giving `σ(p) = 3`.
   - **Counterexample and formalization**: `HyperPoly.example_3_1_2` (`SignChanges.lean`) proves both
     `p.signChanges = 3` and `p.signChanges ≠ 2`.

6. **Remark 3.1.6 (`main.tex`, line 668) — Parity sign in negative
   evaluation points of Grabiner's polynomial**
   - **Printed statement**: Line 668 writes that for consecutive nonzero coefficients `s_k, s_l` of
     Grabiner's polynomial `p(T) = ∑_{i=0}^n s_i (2n)^{-i^2} T^i` satisfying `s_k s_l > 0`, one has
     `p(-(2n)^{2k}) p(-(2n)^{2l}) < 0`.
   - **Note**: Evaluating `p` at `-(2n)^{2m}` introduces the parity factor `(-1)^m` on the
     dominant `i = m` term (`p(-T)` has `i`-th coefficient `(-1)^i c_i`). When `k < l` have the
     **same** parity (`k ≡ l (mod 2)`) and `s_k s_l > 0`, the signs `(-1)^k s_k` and `(-1)^l s_l`
     are equal rather than opposite, so `p(-(2n)^{2k})` and `p(-(2n)^{2l})` have the same sign (and
     conversely, opposite-parity indices with `s_k s_l < 0` produce negative roots).
   - **Counterexample and formalization**: `HyperPoly.remark_3_1_6_same_parity_counterexample`
     (`GrabinerSharpness.lean`) exhibits `s = (1, 0, 1)` (`n = 2, k = 0, l = 2`), where
     `p(T) = 1 + 2^{-8} T^2 = 1 + T^2 / 256` (since `(2n)^{-2^2} = 4^{-4} = 2^{-8}`) is strictly
     positive on `ℝ` so `p(-(4^0)) p(-(4^4)) > 0`. As indicated
     on line 670 (`q(T) := p(-T)`), simultaneous sharpness across all fibers `b ∈ 𝕊` follows cleanly
     from applying Proposition 3.1.5 to both `p(T)` and `p(-T)`, proved unconditionally in
     `HyperPoly.exists_corresponding_eq_mult_sign` (`GrabinerSharpness.lean`).

7. **Example 3.2.2 (`main.tex`, lines 682–685) — Archimedean
   `x ↦ log |x|` versus ultrametric Krull valuations**
   - **Printed statement**: Defines `f : ℝ → ℝ ∪ {0}` (printing `{0}` for `{-∞}`), `x ↦ log |x|`
     with `f(0) = -∞`, and states that `f` is a Krull valuation under Definition 3.2.1.
   - **Note**: Definition 3.2.1(3) (line 678) requires the non-Archimedean ultrametric bound
     `ν(a + b) ≤ max{ν(a), ν(b)}`, whereas at `a = b = 1` the Archimedean map `x ↦ log |x|` yields
     `log |1 + 1| = log 2 > 0 = max{log |1|, log |1|}`.
   - **Counterexample and formalization**: `not_isKrullValuation_realLogAbs` (`Valuations.lean`) disproves
     `IsKrullValuation realLogAbs` on `ℝ`, while `isKrullValuation_ratPadicKrullValuation` and
     `ratPadicKrullValuation_two_two` (`Valuations.lean`) instantiate Definition 3.2.1 on the
     non-Archimedean `p`-adic valuation `q ↦ log |q|_p` on `ℚ`.

8. **Remark 3.2.6 (`main.tex`, lines 701–702) — Surjectivity /
   coefficient-image requirement for lifting polynomials along `τ : ℂ → 𝔽`**
   - **Printed statement**: States that one immediately obtains sharpness of the inequality in
     Theorem 2.1.2 (defined on line 307 as the existence, for every `p̄ ∈ Poly(𝔽)`, of a
     corresponding polynomial `P` achieving equality) under **all** valuative hyperfield
     homomorphisms `τ : ℂ → 𝔽`.
   - **Note**: Equality in Theorem 2.1.2 holds unconditionally for every `p̄ ∈ Poly(𝔽)` and
     every corresponding complex polynomial `P ∈ ℂ[T]` under an arbitrary `τ : ℂ → 𝔽`; however, a
     polynomial `p̄ ∈ Poly(𝔽)` admits a corresponding polynomial over `ℂ` if and only if all of its
     coefficients lie in `range(τ)`. When `τ` is non-surjective (such as the homomorphism
     `ℂ → 𝕋` induced by the trivial Krull valuation `0 ↦ -∞`, `a ≠ 0 ↦ 0`), polynomials over `𝔽`
     with coefficients outside `range(τ)` have no corresponding polynomial in `ℂ[T]`.
   - **Counterexample and formalization**: `HyperPoly.not_exists_corresponding_trivialTropicalHom`
     (`TropicalSharpness.lean`) proves that `T - c` (where `c = (1 : ℝ) ∈ ℝ ∪ {-∞}`, distinct from
     the multiplicative identity `1_𝕋 = (0 : ℝ)`) has no
     corresponding polynomial in `ℂ[T]` under `trivialTropicalHom ℂ`. Unconditional equality for
     every corresponding polynomial is proved in `HyperPoly.sum_rootMultiplicity_eq_mult_valuative_complex`,
     the exact lifting-and-equality characterization `∀ i, p̄.coeff i ∈ Set.range τ` over any
     algebraically closed field is proved in `HyperPoly.exists_corresponding_eq_mult_valuative_iff`,
     and universal sharpness for surjective `τ : ℂ → 𝔽` is proved in
     `HyperPoly.exists_corresponding_eq_mult_valuative_of_surjective` (`TropicalSharpness.lean`).

## Source & Attribution

- **Title**: *Examples on the sharpness of an inequality about multiplicities over hyperfields*
- **Author(s)**: Ziqi Liu
- **Copyright**: Copyright © 2020 Ziqi Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.09492 (`arXiv:2010.09492v1`); DOI: https://doi.org/10.13140/RG.2.2.22666.70089; arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 1.1–3.3 of `arXiv:2010.09492v1`, including hyperfield homomorphisms, polynomial hyperoperations and root multiplicities over Krasner hyperfields, Baker–Lorscheid's fiber root-multiplicity inequality (`Theorem 2.1.2`), sharpness and non-sharpness over the Viro hyperfield `𝕍` (`Section 2.2`) and phase hyperfield `ℙ` (`Section 2.3`), sharpness over the Krasner hyperfield `𝕂` (`Section 2.4`), Descartes' rule `mult_1(p) = σ(p)` over `𝕊` and Grabiner's explicit polynomial construction for `ℝ → 𝕊` (`Section 3.1`), Krull valuations and the fundamental theorem of algebra for the tropical hyperfield `𝕋` plus general valuative hyperfield sharpness (`Section 3.2`), and stringent hyperfields (`Section 3.3`).
- **Open discussion questions**: Section 3.3 concludes with four informal open research questions (`Questions 1–4`, e.g., phase-restricted root bounds in `ℂ[T]`, sharpness across all stringent hyperfields, ordered-blueprint matroid connections, and purely algebraic proofs for `ℝ → 𝕊`). Because these are posed as open research directions rather than proved claims, they are not asserted as theorems; all surrounding mathematical definitions and concrete benchmark instances (`IsStringent` on fields, `𝕂`, `𝕊`, and `ValuativeHyperfield Γ`, together with non-stringency of `𝕍` and `ℙ`) are formalized.
- **Statement discrepancies**: Minor misprints and statement subtleties in `arXiv:2010.09492v1` are documented in `## Formalization Notes` alongside compiling counterexamples and amended statements.

## Shared Upstream Foundations

- `PaperLib.Algebra.Hyperstructure.KrasnerHyperring`: canonical `KrasnerHyperfield`, `DiscreteHyper`, `HyperAdd`, `Polygroup`, and finite hyperaddition sets (`haddList`, `haddSet`).
- `PaperLib.Algebra.Hyperstructure.Multiring`: canonical two-element Krasner hyperfield `KrasnerTwo` (`𝕂`) and sign hyperfield `SignHyperfield` (`𝕊`).
- `PaperLib.Analysis.Polynomial.RootLocation`: Pellet's theorem (`Polynomial.card_roots_lt_eq_of_pellet`, `Polynomial.eval_ne_zero_of_pellet`) used for complex root-modulus exclusion in Section 2.2.
- `Mathlib` & `TauCeti`: `Polynomial`, `Polynomial.rootMultiplicity`, `Polynomial.Splits`, `IsAlgClosed`, `Circle`, `WithBot`, `padicNorm`, and `Valuation`.

## Module Map

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2010_09492/Defs.lean` | §1.1, §1.2, §2.1, §2.3, §3.3 | `HyperfieldHom`, `ValuativeHyperfield`, `TropicalHyperfield`, `PhaseHyperfield`, `ViroHyperfield`, `HyperPoly` (`ofFn`, `X_sub_C`), `IsStringent` |
| `Papers/arxiv_2010_09492/Multiplicity.lean` | §1.1 (Exs 1.1.14–1.1.15), §1.2 (Def 1.2.1 – Def 1.2.5) | `realSignHom` (`ℝ → 𝕊`), `complexViroHom` (`ℂ → 𝕍`), `HyperPoly.eval`, Ex 1.2.2, `HyperPoly.hmul` & `HyperPoly.hadd` (Prop 1.2.3), root equivalence `0 ∈ p(a) ↔ ∃ q, p ∈ (T - a) ⊡ q` (Def 1.2.5) |
| `Papers/arxiv_2010_09492/CorrespondingPoly.lean` | §1.2 (Def 1.2.6 – Prop 1.2.10) | Recursive `HyperPoly.mult` and `HyperPoly.multSet`, degree bounds, Ex 1.2.7, `mapPoly` & `ofPoly`/`toPoly` (`IsCorrespondingPoly`), classical `rootMultiplicity` equivalence, Ex 1.2.9, Prop 1.2.10 |
| `Papers/arxiv_2010_09492/Inequality.lean` | §2.1 (Prop 2.1.1 – Cor 2.1.8) | Root pushforward, `sum_rootMultiplicity_le_mult_mapPoly` and `sum_rootMultiplicity_eq_mult_mapPoly_of_splits` (Theorem 2.1.2), constant-term formula, valuation of `mult 0 p` |
| `Papers/arxiv_2010_09492/ViroSharpness.lean` | §2.2 (Prop 2.2.1 – Ex 2.2.9) | Viro zero-sum criterion, quadratic sharpness under `ℂ → 𝕍`, cubic non-sharpness on `T^3 + 1.6 T^2 + 0.512` (Ex 2.2.4), dominant-coefficient root bounds (Props 2.2.6–2.2.8), cubic sharpness example `T^3 + 5.1 T + 4.096` (Ex 2.2.9) |
| `Papers/arxiv_2010_09492/PhaseAndKrasner.lean` | §2.3, §2.4 | `complexPhaseHom`, cubic sharpness at multiplicities `0, 1, 3` (Prop 2.3.3) and cubic non-sharpness at multiplicity `2` on `T^3 + e^{iπ/24} T^2 + e^{iπ/2} T + e^{i23π/24}` (Ex 2.3.4) under `ℂ → ℙ`, terminal homomorphism `𝔽 → 𝕂`, `deg = mult_0 + mult_1` (Prop 2.4.3), sharpness over `𝕂` (Cor 2.4.4) |
| `Papers/arxiv_2010_09492/SignChanges.lean` | §3.1 (Def 3.1.1 – Rem 3.1.4) | `IsSignChangeAt`, `signChanges`, Descartes' rule over `𝕊` (`mult_one_eq_signChanges`), scalar-multiple and sign-flip symmetries (`mult_negOne_eq_signChanges_negVar`) |
| `Papers/arxiv_2010_09492/GrabinerSharpness.lean` | §3.1 (Prop 3.1.5 – Rem 3.1.6) | Grabiner's explicit polynomial `grabinerPoly`, intermediate-value sign-alternation proof (`exists_real_poly_pos_roots_eq_signChanges`), simultaneous sharpness under `ℝ → 𝕊` (`exists_corresponding_eq_mult_sign`) |
| `Papers/arxiv_2010_09492/Valuations.lean` | §1.1, §1.2, §3.2, §3.3 | Phase open-arc formula, nonemptiness of `hmul`/`hadd`, `IsAddGroupValuation` and `IsKrullValuation`, equivalence with `ValuativeHyperfield`/`TropicalHyperfield` homomorphisms, stringency benchmarks |
| `Papers/arxiv_2010_09492/ValuativeRoots.lean` | §3.2 (Thm 3.2.4, Rem 3.2.6) | Elementary hypersymmetric sets `elemSymHyp`, corner identity for antitone tuples, permutation uniqueness (`exists_perm_of_mem_elemSymHyp_valuative`), multiplicity-counting formula (`mult_eq_card_of_mem_elemSymHyp_valuative`) |
| `Papers/arxiv_2010_09492/TropicalSharpness.lean` | §3.2 (Thm 3.2.4 – Rem 3.2.6) | Newton-polygon slope factorization (`fundamental_theorem_tropical`), `deg_eq_sum_mult_tropical` (Corollary 3.2.5), valuative equality and corresponding-polynomial characterization |
