module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05846.Diagonalization
public import Papers.arxiv_2010_05846.LaserAppendix
public import Papers.arxiv_2010_05846.TensorValue
public import Papers.arxiv_2010_05846.CoppersmithWinogradRank
public import Papers.arxiv_2010_05846.LaserBlocks
public import Papers.arxiv_2010_05846.LaserMethod
public import Papers.arxiv_2010_05846.LaserOptimization
public import Papers.arxiv_2010_05846.CoppersmithWinograd

/-!
# A Refined Laser Method and Faster Matrix Multiplication (`arXiv:2010.05846`)

Umbrella module for the Lean 4 formalization of:

* Josh Alman and Virginia Vassilevska Williams, *"A Refined Laser Method and Faster Matrix
  Multiplication"*, `arXiv:2010.05846` (TheoretiCS, Vol. 3, 2024, `DOI: 10.46298/theoretics.24.21`).

All declarations in `Papers.arxiv_2010_05846` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom or megatheorem axioms:

* `Papers.arxiv_2010_05846.Diagonalization` — Section 3 probabilistic zeroing-out diagonalization
  (`thm:newidea`, Theorem 3.1) and `n log n / √m` optimality of diagonalization (`thm:opt1`,
  `thm:opt2`, Theorems 3.2 and 3.3, including tensor-level optimality on `TriTensor`).
* `Papers.arxiv_2010_05846.TensorValue` — Sections 2.5–2.7 tensor symmetrization `symTensor` and
  randomized asymptotic `τ`-value `tauValue` (`V_τ(T)`), super-multiplicativity, power invariance,
  super-additivity, and `V_τ(⟨a, b, c⟩) = (abc)^τ` for `τ ≥ 2 / 3`.
* `Papers.arxiv_2010_05846.CoppersmithWinogradRank` — Section 2.4 Schönhage's asymptotic sum
  inequality (`thm:schonhage`), `CslibFrontier` tensor/circuit bridges (`cslib_omega_le_matMulExp`),
  Section 2.8 Coppersmith–Winograd tensor `cwTensor` and asymptotic rank `R̃(CW_q) = q + 2` over
  arbitrary fields, and Section 2.9 Salem–Spencer 3-AP-free subsets in `ZMod M` (`thm:SS`).
* `Papers.arxiv_2010_05846.LaserAppendix` — Section 2.1 multinomial entropy bounds, Section 4
  `P`-partitioned tensor carriers (`PPartitionedTensor`), Appendix A grid rounding and continuity
  (`Lemma A.1`), and Appendix B probabilistic ratio bound (`lem:apppowermean`).
* `Papers.arxiv_2010_05846.LaserBlocks` — Section 4 block decomposition, free property, uniform
  projection fibers, `ZMod M` linear independence, and overlap pruning.
* `Papers.arxiv_2010_05846.LaserMethod` — Section 4 **Theorem 4.1 (`refined_laser_method`,
  `thm:main`)**: `α_V · α_B · √(α_N / max_{β ∈ D_α} β_N) ≤ V_τ(T)`.
* `Papers.arxiv_2010_05846.LaserOptimization` — Section 5 marginal optimization decomposition,
  strict concavity of `log α_N`, unique maximizers for Problem 1 and Problem 2 on `D_γ`, and
  Section 5.2 Heuristics 2 and 4.
* `Papers.arxiv_2010_05846.CoppersmithWinograd` — Sections 6.1–6.4 partitions of `CW_q` and
  `CW_q^⊗t`, recursive splitting of `T^{2s}_{IJK}`, exact merging of `T^t_{I, J, 0}` and sharp
  cardinality formula, unconditional exponent bound `matMulExp F ≤ 27 / 11 < 5 / 2` (and
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F < 5 / 2`) over every field `F`, Section
  6.4 formalization-note counterexamples, and non-degenerate strict-penalty witness on `CW_q^⊗2`.
-/

public section

namespace Papers.arxiv_2010_05846

end Papers.arxiv_2010_05846
