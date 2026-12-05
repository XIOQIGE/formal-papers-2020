# The Pelletier–Ressayre Hidden Symmetry for Littlewood–Richardson Coefficients (`arxiv-2008.06128`)

## Source & Attribution

- **Title**: *The Pelletier–Ressayre hidden symmetry for Littlewood–Richardson coefficients*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2008.06128 (`arXiv:2008.06128`); DOI: [`10.5070/c61055382`](https://doi.org/10.5070/c61055382); *Combinatorial Theory* (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Informal Source**: `lrhspr.tex`
- **Root Lean Module**: `'Papers.arxiv_2008_06128'` (`Papers/arxiv_2008_06128.lean`)

## Scope

- All formalizable definitions, conventions, examples, lemmas, propositions, theorems, and corollaries across Sections 1–5 of `lrhspr.tex` are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.
- Open questions in the source (`quest.unique.c`, `quest.f.unique`, and informal heuristic questions) are reflected honestly via concrete invariant predicates (`SatisfiesStepInvariants`, `SatisfiesProdInvariant`), explicit `MinTropical ℤ` counterexamples demonstrating failure in general semifields, and proved positive uniqueness theorems over domain-embeddable semifields and $\mathbb{Q}_+$.

## Architecture

### Shared `PaperLib` Foundations

1. **`PaperLib.Algebra.Tropical.Semiring`**:
   - `IdempotentSemiring`, `MinTropical` / `MaxTropical` extended semirings and semifields, negation duality, and `TauCeti.CoefficientSemifield` instances and homomorphisms on `MinTropical G` and `MaxTropical G`.
2. **`PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Pieri`**:
   - `ExtendedSchur.hPlusLaurent`, `ExtendedSchur.hMinusLaurent`, `ExtendedSchur.invertLaurent_schurLaurent`, `ExtendedSchur.SnakeInterlaces`, extended Pieri rules `ExtendedSchur.hPlusLaurent_mul_schurLaurent` and `ExtendedSchur.hMinusLaurent_mul_schurLaurent`, and linear independence `ExtendedSchur.linearIndependent_schurLaurent` over arbitrary commutative rings `R`.
3. **`PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Koike`**:
   - All-integer $h$–$e$ convolution `ExtendedSchur.sum_esymmLaurent_mul_hsymmLaurent`, composite snakes `ExtendedSchur.koikeTuple` ($b \ominus a$), Koike's composite Jacobi–Trudi identity `ExtendedSchur.schurLaurent_koikeTuple`, its $p = 0$ polynomial reduction, the $(p, q) = (1, 1)$ 2×2 determinantal formula `ExtendedSchur.schurLaurent_koikeTuple_one_one`, and contragredient duality.

### `Papers.arxiv_2008_06128` Paper Modules

All paper declarations live inside `namespace Papers.arxiv_2008_06128` (split across sub-namespaces `PelletierRessayre` and `BirationalInvolution`):

1. **`Papers.arxiv_2008_06128.LaurentSchur`** (§§4.1–4.3):
   - Laurent monomial $x_\Pi^m$ (`xProd`, `xProdZPow`), snakes (`IsSnake`, `IsNonnegSnake`, shifts `snakeAddConst`/`snakeSubConst`, dual `snakeDual`, staircase `snakeRho`), Laurent alternants (`alternantLaurent`, regularity `isRegular_alternantLaurent_rho`, Vandermonde division `exists_mul_alternantLaurent_rho`), extended Schur Laurent polynomials (`schurLaurentBar`), linear independence, contragredient duality, `hPlusLaurent`/`hMinusLaurent`, snake size `snakeSize`, and extended Pieri rules.
2. **`Papers.arxiv_2008_06128.SemifieldInvolution`** (§3):
   - Subtraction-free semifield involution `BirationalInvolution.semifieldInvolution` and auxiliary sums `semifieldT`, 4-variable explicit case (`semifieldInvolution_fin4`), stepwise recurrences (`lem.f.steps` `(a)`–`(k)`), characterization lemma `semifieldInvolution_eq_of_formula`, four main properties (`thm.f.full` `(a)`–`(d)`), and equal-product fixed-point criterion (`semifieldInvolution_eq_self_of_prod_eq`).
3. **`Papers.arxiv_2008_06128.HookSets`** (§§4.4–4.5, §5.1):
   - Composite hook snakes `snakeOminus`, double-Pieri expansion `hMinusLaurent_mul_hPlusLaurent` / `schurLaurentBar_snakeOminus`, hook rectangle partitions `hookRectanglePartition` ($(a+b, a^{n-2})$), double-Pieri intersection sets `rmabSet` ($R_{\mu,a,b}(\gamma)$) and expansion `hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar`, integer-indexed Littlewood–Richardson coefficients `lrCoeff`, hook-rectangle difference formula `lrCoeff_hookRectanglePartition_eq`, Koike's composite Jacobi–Trudi identity `schurLaurentBar_koikeTuple`, and elementary contragredient remark `invertLaurent_esymmLaurent_eq_xProdZPow`.
4. **`Papers.arxiv_2008_06128.MainTheorem`** (§2, §§4.6–4.7):
   - Min-tropical specialization `fZTau` and `fZ` (`fZ_eq_untrop_semifieldInvolution`), properties (`fZ_involutive`, `sum_fZ_add_eq`, `fZ_step_invariant`, `sum_min_sub_fZ`, `snakeSize_fZ_sub`, `min_fZ_sub_eq_max_sub`, `sum_sub_min_fZ`, `fZ_eq_of_eq_fZ`), cardinality symmetry `card_rmabSet_fZ`, characterization `fZ_eq_of_formula`, modulo-$n$ map `pelletierRessayrePhi` (`hashMod`, `hashModFin`, `pelletierRessayreTau`, `pelletierRessayreEta`), tropical-shift bridge `pelletierRessayrePhi_eq_fZ`, finale identity `lrCoeff_hookRectanglePartition_fZ`, and the main Pelletier–Ressayre hidden symmetry theorem (`pelletierRessayrePhi_bijective`, `lrCoeff_pelletierRessayrePhi`, `pelletierRessayre_symmetry`).
5. **`Papers.arxiv_2008_06128.SemifieldUniqueness`** (§§5.2–5.3):
   - Cyclic step invariants `SatisfiesStepInvariants`, sum/product invariant `SatisfiesProdInvariant`, explicit `MinTropical ℤ` counterexamples (`example_unique_c_minTropical`, `example_unique_bc_minTropical`), uniqueness theorems over domain-embeddable semifields and $\mathbb{Q}_{>0}$ (`eq_self_or_semifieldInvolution_of_satisfiesStepInvariants`, `eq_semifieldInvolution_qplus_of_stepInvariants_and_prod`), birational $R$-matrix `birationalRMatrix` ($\eta$), bridge `semifieldInvolution_eq_birationalRMatrix`, and gauge equivariance (`semifieldInvolution_gauge`, `birationalRMatrix_gauge`).

## Intended-Domain & Hypothesis-Sharpness Witnesses

- **Main Theorem ($n = 4$ intended-domain witness)**: `PelletierRessayre.example_pelletierRessayre_fin4` verifies Grinberg's §2 example ($n = 4$, $a = 1$, $b = 4$, $\alpha = (5,1,1,0)$, $\beta = (5,4,4,0)$, $\mu = (2,1,0,0)$, $\omega = (5,3,2,0)$) with $\varphi(\omega) = (5,5,5,1) \neq \omega$ and $c^\omega_{\alpha,\mu} = c^{\varphi(\omega)}_{\beta,\mu} = 1$.
- **Hypothesis-sharpness ($n \ge 2$)**: `PelletierRessayre.exists_thmMain_n2_sharpness_witness` exhibits $n = 1$, $a = 1$, $b = 2$, $\mu = (0)$, $\omega = (3)$ where $c^\omega_{\alpha,\mu} = 1 \neq 0 = c^{\varphi(\omega)}_{\beta,\mu}$, showing `2 ≤ n` is essential.
- **Additional domain/sharpness witnesses**: `BirationalInvolution.exists_qplus_semifieldInvolution_nontrivial`, `BirationalInvolution.exists_minTropical_semifieldInvolution_nontrivial`, `BirationalInvolution.exists_qplus_birationalRMatrix_gauge_nontrivial`, `PelletierRessayre.exists_schurLaurentBar_pieri_witness`, `PelletierRessayre.exists_laurentSchur_sharpness_witness`, `PelletierRessayre.exists_hookSets_witness`, and `PelletierRessayre.exists_hookSets_n2_sharpness_witness`.

## Source-to-Lean Correspondence

All paper declarations below are under `Papers.arxiv_2008_06128`:

| Source Label (`lrhspr.tex`) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| `sect.not`, `eq.lrcoeff.def` | `HookSets` | `PelletierRessayre.lrCoeff`, `schurLaurentBar_mul_schurLaurentBar_eq_sum_lrCoeff` |
| `thm.main` | `MainTheorem` | `PelletierRessayre.pelletierRessayrePhi`, `pelletierRessayrePhi_bijective`, `lrCoeff_pelletierRessayrePhi`, `pelletierRessayre_symmetry` |
| §2 Example (`thm.main`) | `MainTheorem` | `PelletierRessayre.example_pelletierRessayre_fin4` |
| `def.semifield`, `exa.semifield.*` | `SemifieldInvolution` / `PaperLib` | `TauCeti.CoefficientSemifield`, `TauCeti.CoefficientSemifield.instUnits`, `MinTropical.instCoefficientSemifield` |
| `conv.semifield.notations`, `conv.bir.*`, `lem.aprod` | `SemifieldInvolution` | `BirationalInvolution.sumUpTo`, `periodicEntry`, `prod_periodicEntry_eq` |
| `def.f`, `exa.f.4`, `lem.f.steps`, `lem.f.back*`, `thm.f.full`, `prop.f.equal-case` | `SemifieldInvolution` | `BirationalInvolution.semifieldT`, `semifieldInvolution`, `semifieldInvolution_fin4`, `semifieldInvolution_involutive`, `prod_semifieldInvolution_mul`, `semifieldInvolution_step_invariant`, `prod_add_div_semifieldInvolution`, `semifieldInvolution_eq_self_of_prod_eq` |
| `def.laurent` .. `prop.alt.pieri2` (§§4.1–4.3) | `LaurentSchur` | `PelletierRessayre.xProdZPow`, `IsSnake`, `alternantLaurent`, `schurLaurentBar`, `linearIndependent_schurLaurentBar`, `invertLaurent_schurLaurentBar`, `hPlusLaurent_mul_schurLaurentBar`, `hMinusLaurent_mul_schurLaurentBar` |
| `def.ominus` .. `cor.Rmab.lr` (§§4.4–4.5) | `HookSets` | `PelletierRessayre.snakeOminus`, `hMinusLaurent_mul_hPlusLaurent`, `hookRectanglePartition`, `rmabSet`, `lrCoeff_hookRectanglePartition_eq` |
| `def.fZ` .. `lem.finale.1` (§§4.6–4.7) | `MainTheorem` | `PelletierRessayre.fZTau`, `fZ`, `fZ_eq_untrop_semifieldInvolution`, `fZ_involutive`, `sum_fZ_add_eq`, `fZ_step_invariant`, `sum_min_sub_fZ`, `card_rmabSet_fZ`, `fZ_eq_of_formula`, `pelletierRessayrePhi_eq_fZ`, `lrCoeff_hookRectanglePartition_fZ` |
| `prop.jt`, §5.1 Remark | `HookSets` | `PelletierRessayre.isSnake_koikeTuple`, `schurLaurentBar_koikeTuple`, `invertLaurent_esymmLaurent_eq_xProdZPow` |
| `quest.unique.c`, `prop.unique.c.Qplus`, `quest.f.unique`, `prop.unique.bc.Qplus` (§5.2) | `SemifieldUniqueness` | `BirationalInvolution.SatisfiesStepInvariants`, `SatisfiesProdInvariant`, `example_unique_c_minTropical`, `example_unique_bc_minTropical`, `eq_self_or_semifieldInvolution_of_satisfiesStepInvariants`, `eq_semifieldInvolution_qplus_of_stepInvariants_and_prod` |
| `def.eta`, `def.n-tup-frac`, `thm.eta-f1`, `prop.fu-gauge`, `prop.eta-gauge` (§5.3) | `SemifieldUniqueness` | `BirationalInvolution.birationalRMatrix`, `tupleMul`, `tupleDiv`, `semifieldInvolution_eq_birationalRMatrix`, `semifieldInvolution_gauge`, `birationalRMatrix_gauge` |
