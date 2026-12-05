# Formalization of `arXiv:2011.08296` (*Discrete logarithm problem in some families of sandpile groups*)

Lean 4 formalization of Krisztián Dsupin and Szabolcs Tengely, *Discrete logarithm problem in some families of sandpile groups* (`arXiv:2011.08296`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.

## Source & Attribution

- **Title**: *Discrete logarithm problem in some families of sandpile groups*
- **Author(s)**: Krisztián Dsupin, Szabolcs Tengely
- **Copyright**: Copyright © 2020 Krisztián Dsupin, Szabolcs Tengely (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08296 (`arXiv:2011.08296`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- Every mathematical construction, parametric reduction, figure, group-order table, and worked discrete logarithm example in Sections 1–4 of `DLP_Sandpile_DsupinTengely.tex` is formalized inside `namespace Papers.arxiv_2011_08296` on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Section 3 SageMath CPU timings (Table 2, `L388–405`)**: All nine group orders (`n = 29, 31, ..., 45`) are formally proved (`wheelGraph_table2_orders`); the empirical SageMath CPU millisecond timings (`51ms`–`89ms`) are runtime benchmark measurements and outside formal mathematical proof scope.
- **Section 4 numerical erratum and repair (`L551–568`)**: Two numerical discrepancies in the `B_{(3,7,10)}` worked example (edge potential sign convention and the printed divisors `c₁`, `c₂`) are documented in [Formalization Notes](#formalization-notes), proved false on the literal statements under all standing assumptions (`banana3710_literal_potential_sum_poleDiff_ne`, `banana3710_literal_potential_sum_repairedDiv_ne`, `banana3710_printedDiv1_pairing_ne_printed`, `banana3710_printed_hundred_ne`), and sharply repaired (`bananaPotential_edge_diff`, `banana3710RepairedDiv1`, `banana3710RepairedDiv2`) so that `x • [c₁'] = [c₂'] ↔ x ≡ 100 [ZMOD 121]`.

## Paper Module Map

All paper-specific declarations are exported by [Papers/arxiv_2011_08296.lean](Papers/arxiv_2011_08296/):

- [`Papers/arxiv_2011_08296/Defs.lean`](Papers/arxiv_2011_08296/Defs.lean): Explicit graph equivalences, Laplacian and pseudoinverse matrices, generators, and divisors for `C_7^2` (`c72*`), `W_7` (`w7*`), and `B_{(3,7,10)}` (`banana3710*`, both printed and repaired).
- [`Papers/arxiv_2011_08296/MonodromyDLP.lean`](Papers/arxiv_2011_08296/MonodromyDLP.lean): Shokrieh's monodromy pairing `monodromyDot` and `monodromyPairing`, exact identity with the reduced Laplacian inverse (`monodromyDot_eq_reduced`), critical-group descent `criticalGroupPairing` with symmetry and nondegeneracy (`criticalGroupPairing_eq_zero_left_iff`), the sink-lift bridge `sinkLiftDegZero` to deterministic sandpile stabilization `SimpleGraph.detStab` (`detStab_eq_of_nsmul_toCriticalGroup_eq`), and general generator-pairing DLP reduction (`zsmul_eq_iff_forall_criticalGroupPairing_eq`).
- [`Papers/arxiv_2011_08296/SquareCycle.lean`](Papers/arxiv_2011_08296/SquareCycle.lean): Section 2 (`L90–250`, Figure 1) — `C_n^2` adjacency and Hou–Woo–Chen group structure (`squareCycle_criticalGroupEquiv`), Cline–Plemmons–Worm circulant pseudoinverse (`pinv_lapMatrix_squareCycleGraph_real`) and eigenvalue zero locus (`squareCycle_circulantEigenvalue_eq_zero_iff`), parametric CRT DLP reduction (`squareCycle_dlp_iff_modEq_lcm`), Figure 1 verification (`squareCycleSeven_figure1_summary`), and the `C_7^2` example (`isMoorePenroseInverse_c72Lap_c72Pinv`, `c72Gen_closure_eq_top`, `c72_dlp_iff`, `c72_dlp_witness`, `c72_detStab_twenty_c72Div1Rim`).
- [`Papers/arxiv_2011_08296/Wheel.lean`](Papers/arxiv_2011_08296/Wheel.lean): Section 3 (`L251–406`, Figure 2, Tables 1–2) — odd/even wheel critical-group equivalences (`wheelGraphCriticalGroupEquivOdd`, `wheelGraphCriticalGroupEquivEven`), Biggs odd-wheel DLP reduction (`oddWheel_zsmul_eq_iff_criticalGroupPairing_eq`), Table 1 and Table 2 order verifications (`wheelGraph_table1_orders`, `wheelGraph_table2_orders`), Figure 2 adjacency (`w7_adj_zero_iff`, `w7_adj_succ_iff`), `W_7` pseudoinverse and generators (`w7_isMoorePenroseInverse`, `w7_addSubgroup_closure_gens_eq_top`), critical-group and sandpile DLP equivalences (`w7_criticalGroup_dlp_iff`, `w7_detStab_fifteen`, `w7_sandpile_dlp_iff`).
- [`Papers/arxiv_2011_08296/SubdividedBanana.lean`](Papers/arxiv_2011_08296/SubdividedBanana.lean): Section 4 (`L407–568`, Figure 3) — Gaudet–Jensen–Ranganathan–Wawrykow–Weisman cyclic Jacobian and pairing proposition (`gaudetEtAl_banana_proposition`), potential-based DLP equivalence (`banana_zsmul_eq_iff_pairing_eq`, `banana_zsmul_eq_iff_diophantine`), Figure 3 `B_{(3,7,10)}` structure and potential evaluation (`banana3710_fig3_adj_iff`, `banana3710_potential_values`), literal `f(e_h) - f(e_t) = b_i` sign disproofs (`banana3710_literal_edge_diff_inhabited`, `literal_potential_sum_eq_neg_monodromyPairing`, `banana3710_literal_potential_sum_poleDiff_ne`, `banana3710_literal_potential_sum_repairedDiv_ne`), printed-divisor disproofs (`banana3710_printedDiv1_pairing_ne_printed`, `banana3710_printedDiv2_pairing_ne_printed`, `banana3710_printed_hundred_ne`, `banana3710_printed_dlp_iff`), and sharp repair (`bananaPotential_edge_diff`, `banana3710_repairedDiv1_monodromyPairing`, `banana3710_repairedDiv2_monodromyPairing`, `banana3710_repaired_dlp_iff`, `banana3710_repaired_dlp_hundred`).

## Shared Library Modules (`PaperLib/`)

Paper-independent reusable foundations added or used alongside existing `Mathlib` and `PaperLib` modules:

- [`PaperLib/LinearAlgebra/Matrix/CirculantMoorePenrose.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/CirculantMoorePenrose.lean): Cline–Plemmons–Worm (`k = 1`) spectral first-row formula for Moore–Penrose pseudoinverses of circulant matrices over `*`-fields, `ℂ`, and `ℝ`.
- [`PaperLib/Combinatorics/SimpleGraph/SquareCycle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SquareCycle.lean): Square cycle graph `C_n^2`, `4`-regular multigraph circulant Laplacian, and the Hou–Woo–Chen critical-group classification for `n ≥ 5`.
- [`PaperLib/Combinatorics/SimpleGraph/WheelGenerators.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/WheelGenerators.lean): Canonical isomorphism `wheelCriticalGroup n ≃+ (wheelGraph n).criticalGroup` and Biggs's pair of generators for odd wheels (`n ≥ 3`).
- [`PaperLib/Combinatorics/Sandpile/SubdividedBanana.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Sandpile/SubdividedBanana.lean): Subdivided banana multigraph `B_s`, spanning-tree characterization and count, potential function, cyclic Jacobian equivalence to `ZMod (p ^ r)`, and Gaudet et al. monodromy pairing formula.
- Reused existing carriers: `PaperLib/Combinatorics/ChipFiring/CriticalGroup.lean`, `PaperLib/Combinatorics/Sandpile/{Basic,Duality,Abelian}.lean`, `PaperLib/Combinatorics/SimpleGraph/WheelCriticalGroup.lean`, and `PaperLib/LinearAlgebra/Matrix/{CirculantSpectral,GeneralizedInverse,MoorePenrose}.lean`.

## Formalization Notes

Source manuscript: Krisztián Dsupin and Szabolcs Tengely, *Discrete logarithm problem in some families of sandpile groups*, `arXiv:2011.08296` (`DLP_Sandpile_DsupinTengely.tex`).

### Section 4: `B_{(3,7,10)}` Edge-Potential Sign Convention and Worked-Example Divisors (`L551–568`)

In Section 4 (`L549–568`), the paper computes the pairing on the subdivided banana graph `B_{(3,7,10)}` (Figure 3, `L489–532`) for two degree-zero divisors `\overline{c_1}` and `\overline{c_2}` using a potential function `f : V(G) → ℤ` and concludes `x ≡ 100 (mod 121)`. Two discrepancies appear in the printed formulas under all standing hypotheses of Section 4 (`s = (3, 7, 10)`, `p = 11`, `r = 2`, `121` spanning trees, cyclic sandpile group generated by `D = v_0 - v_1`):

1. **Edge-difference sign convention (`L555`)**: For each edge `e` on branch `i` oriented toward the sink `v_1` (`e_t` closer to `v_0`, `e_h` closer to `v_1`), the paper writes
   $$b_i = f(e_h) - f(e_t),$$
   with `f(v_1) = 0` implicitly normalizing the pairing `(1/121) ∑_v D_1(v) f(v)` (`L558`). Under literal `f(e_h) - f(e_t) = b_i`, `f` increases toward `v_1`, so `f(v_0) = -210` and `(1/121) ∑_v D_1(v) f(v)` agrees with `Sandpile.sandpilePairingSelf` (the negated sign `-⟨D, D_1⟩` under `D - A`). Matching the positive sign of `monodromyPairing` (`L194`, `d_1ᵀ (D - A)^+ d_2`) requires `f(e_t) - f(e_h) = b_i` (`bananaPotential_edge_diff`, giving `f(0) = 210`, `f(1) = 0`).
2. **Printed divisors `c_1`, `c_2` vs. stated pairing values and DLP solution (`L551–552, L562, L568`)**:
   Under the Figure 3 vertex numbering `0..18` (`L489–507`, formalized by `Papers.arxiv_2011_08296.banana3710VertexEquiv`), the printed tuples
   - `c_1 = (2, -17, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1)` (`L551`, `0` at vertices `9` and `12`, formalized as `Papers.arxiv_2011_08296.banana3710PrintedDiv1`), and
   - `c_2 = (2, -17, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1)` (`L552`, `0` at vertices `6` and `16`, formalized as `Papers.arxiv_2011_08296.banana3710PrintedDiv2`)
   evaluate to potential sums `2028` and `2022` (`banana3710_printedDiv1_potentialEval`, `banana3710_printedDiv2_potentialEval`), giving pairings `92/121` and `86/121` (or `29/121` and `35/121` under the negated `sandpilePairingSelf` sign), rather than `95/121` and `62/121` (`L562`). Moreover, `[c_1] = 103 • [D]` and `[c_2] = 20 • [D]`, so `100 • [c_1] ≠ [c_2]`; the true discrete logarithm for the printed divisors is `x ≡ 93 [ZMOD 121]`.

### Formalized Disproofs (Standard Lean Axioms)

In [`Papers/arxiv_2011_08296/SubdividedBanana.lean`](Papers/arxiv_2011_08296/SubdividedBanana.lean), under all standing hypotheses of Section 4 (`banana3710_simple`, `banana3710_connected`, `banana3710_spanningTreeCount`, `banana3710_isAddCyclic`):

- `Papers.arxiv_2011_08296.bananaPotential_neg_satisfies_literal_edge_diff` and `Papers.arxiv_2011_08296.banana3710_literal_edge_diff_inhabited`: non-vacuity witnesses showing `-bananaPotential` satisfies the literal edge condition `f(w_{i, k + 1}) - f(w_{i, k}) = b_i` (`L555`) with `f(v_1) = 0`.
- `Papers.arxiv_2011_08296.literal_potential_sum_eq_neg_monodromyPairing`: for *every* `f` satisfying `f(w_{i, k + 1}) - f(w_{i, k}) = b_i` and every degree-zero divisor `D_1`, the sum `(1 / τ(B_s)) ∑_v D_1(v) f(v)` negates `bananaMonodromyPairing [D] [D_1]`.
- `Papers.arxiv_2011_08296.banana3710_literal_potential_sum_poleDiff_ne`: for *every* `f` satisfying the literal `L555` condition on `B_{(3,7,10)}`, the literal `L558` sum at `D = v_0 - v_1` equals `32/121` (`≠ 89/121`, contradicting Proposition `L544` and `bananaMonodromyPairing [D] [D]`).
- `Papers.arxiv_2011_08296.banana3710_literal_potential_sum_repairedDiv_ne`: for *every* `f` satisfying the literal `L555` condition on `B_{(3,7,10)}`, the literal `L558` sums at `c_1'` (`0@7,15`) and `c_2'` (`0@8,12`) equal `26/121 ≠ 95/121` and `59/121 ≠ 62/121`, requiring the repaired sign `f(e_t) - f(e_h) = b_i` (`bananaPotential_edge_diff`).
- `Papers.arxiv_2011_08296.banana3710_printedDiv1_pairing_ne_printed`: for `banana3710PrintedDiv1`, neither `bananaMonodromyPairing` (`92/121`), `-bananaMonodromyPairing` (`29/121`), nor `sandpilePairingSelf` (`29/121`) equals `95/121` or `62/121` in `AddCircle (1 : ℝ)`.
- `Papers.arxiv_2011_08296.banana3710_printedDiv2_pairing_ne_printed`: for `banana3710PrintedDiv2`, neither `bananaMonodromyPairing` (`86/121`), `-bananaMonodromyPairing` (`35/121`), nor `sandpilePairingSelf` (`35/121`) equals `95/121` or `62/121` in `AddCircle (1 : ℝ)`.
- `Papers.arxiv_2011_08296.banana3710_printed_hundred_ne`: `(100 : ℤ) • [c_1] ≠ [c_2]` in `SandpileGroup B_{(3,7,10)}`.
- `Papers.arxiv_2011_08296.banana3710_printed_dlp_iff` and `Papers.arxiv_2011_08296.banana3710_printed_dlp_ninetyThree`: `x • [c_1] = [c_2] ↔ x ≡ 93 [ZMOD 121]`.

### Sharp Repair (`c_1'`, `c_2'`)

Replacing only the positions of the two `0` entries yields `Papers.arxiv_2011_08296.banana3710RepairedDiv1` (`0` at vertices `7` and `15`) and `Papers.arxiv_2011_08296.banana3710RepairedDiv2` (`0` at vertices `8` and `12`), which are proved in `SubdividedBanana.lean` to satisfy all claims of `L557–568`:

- `Papers.arxiv_2011_08296.banana3710_repairedDiv1_potentialEval` (`2031`) and `Papers.arxiv_2011_08296.banana3710_repairedDiv1_monodromyPairing` (`95/121`);
- `Papers.arxiv_2011_08296.banana3710_repairedDiv2_potentialEval` (`1998`) and `Papers.arxiv_2011_08296.banana3710_repairedDiv2_monodromyPairing` (`62/121`);
- `Papers.arxiv_2011_08296.banana3710_diophantine_iff` (`62 = 95 x + 121 y ↔ ∃ t, x = -868 + 121 t ∧ y = 682 - 95 t`);
- `Papers.arxiv_2011_08296.banana3710_repaired_dlp_iff` and `Papers.arxiv_2011_08296.banana3710_repaired_dlp_hundred` (`x • [c_1'] = [c_2'] ↔ x ≡ 100 [ZMOD 121]`).
