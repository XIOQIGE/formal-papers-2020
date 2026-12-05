# Is FFT Fast Enough for Beyond-5G Communications? (`arXiv:2012.07497v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Saulo Queiroz, João P. Vilela, and Edmundo Monteiro, *Is FFT Fast Enough for Beyond-5G
> Communications?* (compiled TeX title: *Is FFT Fast Enough for Beyond 5G Communications? A
> Throughput-Complexity Analysis for OFDM Signals*), `arXiv:2012.07497v1`, DOI
> [10.1109/ACCESS.2022.3210519](https://doi.org/10.1109/ACCESS.2022.3210519).

## Formalization Notes

The mathematical results of Saulo Queiroz, João P. Vilela, and Edmundo Monteiro, *Is FFT Fast
Enough for Beyond-5G Communications?* (compiled TeX title: *Is FFT Fast Enough for Beyond 5G
Communications? A Throughput-Complexity Analysis for OFDM Signals*, `arXiv:2012.07497v1`,
`pdft.tex`) hold as stated. Below we record two minor display-equation
typos in intermediate background formulas of `arXiv:2012.07497v1`, together with their compiling
counterexamples and amended identities in `namespace Papers.arxiv_2012_07497`.

### 1. Repeated Twiddle Factor in Display Definition of $O_k$ (`pdft.tex`, lines 409 and 416–417)

- **Compiled location**: Subsection II-B, Eq.  (`pdft.tex`, line 409) paired with
  Eqs. – (`pdft.tex`, lines 416–417).
- **Statement in `arXiv:2012.07497v1`**: Line 409 writes
  $$O_k = e^{-j\frac{2\pi}{N}k} \sum_{t=0}^{N/2 - 1} Y_{2t+1} e^{-j\frac{2\pi}{N/2} t k},$$
  whereas line 411 states in prose that $O_k$ denotes the $(N/2)$-point DFT of the odd-indexed
  samples, and lines 416–417 write $X_k = E_k + e^{-j\frac{2\pi}{N}k} O_k$ and
  $X_{k+N/2} = E_k - e^{-j\frac{2\pi}{N}k} O_k$. Substituting line 409 literally into line 416
  multiplies the odd-indexed $(N/2)$-point DFT by $e^{-j 2\pi k / N}$ twice ($e^{-j 4\pi k / N}$).
- **Counterexample and formalization**: On $N = 4 = 2 \cdot 2$, $Y = (0, 1, 0, 0)$, and $k = 1$, we have
  $E_1 = 0$, the un-twiddled 2-point odd DFT is $1$, $\omega = e^{-2\pi i / 4} = -i$, and
  $(\mathrm{dftFin}\,4\,Y)_1 = -i$, whereas $E_1 + \omega (\omega \cdot 1) = -1 \ne -i$. This
  discrepancy is verified in
  `Papers.arxiv_2012_07497.danielsonLanczos_double_twiddle_counterexample`
  (`Papers/arxiv_2012_07497/NyquistTradeoff.lean`), and the exact radix-2 Danielson–Lanczos
  identities with $O_k = \mathrm{dftFin}\,M\,(\mathrm{oddHalf}\,M\,Y)_k$ matching line 411 are
  proved in `dftFin_two_mul_lt` and `dftFin_two_mul_add`.

### 2. Normalization Factor $1/L$ and Index Upper Endpoint in Vector-OFDM Equations (`pdft.tex`, lines 745–746)

- **Compiled location**: Subsection III-B (`pdft.tex`, lines 745–746, unnumbered display equations
  preceding Algorithm 1).
- **Statement in `arXiv:2012.07497v1`**: Lines 745–746 write both the inverse vector-block transform
  and the forward vector-block transform with a prefactor of $\frac{1}{L}$, and write the index
  ranges as $q = 0, 1, \dots, L$ and $l = 0, 1, \dots, L$ (whereas Eq.  on
  lines 736–738 and Algorithm 1 on lines 763–781 use $0, 1, \dots, L - 1$ without the extra
  $\frac{1}{L}$ on both sides).
- **Counterexample and formalization**: Placing $\frac{1}{L}$ on both `ZMod.blockIDFT` and `ZMod.blockDFT`
  yields $\frac{1}{L}\,\mathcal{F}_{L,M}(\mathcal{F}_{L,M}^{-1}(X)) = \frac{1}{L} X \ne X$ for every
  $L \ge 2$ and every nonzero $X \in \mathrm{Fin}(L M) \to \mathbb{C}$, proved in
  `Papers.arxiv_2012_07497.inv_smul_blockDFT_blockIDFT_ne_self` and
  `Papers.arxiv_2012_07497.exists_nonzero_double_inv_smul_ne_self`
  (`Papers/arxiv_2012_07497/ParameterizedDFT.lean`), while `Finset.Icc 0 L` has cardinality $L + 1$
  with the $q = L$ sum duplicating $q = 0$ by periodicity (`vofdm_periodic_block_at_L`). Exact
  round-trip inversion over `0, ..., L - 1` (`Fin L` / `ZMod L`) is proved in
  `ZMod.blockDFT_blockIDFT`, `ZMod.inv_smul_blockDFT_blockUnnormalizedIDFT`, and
  `inv_smul_blockDFT_pdftRun`.

## Source & Attribution

- **Title**: *Is FFT Fast Enough for Beyond-5G Communications?* (compiled TeX title: *Is FFT Fast
  Enough for Beyond 5G Communications? A Throughput-Complexity Analysis for OFDM Signals*)
- **Author(s)**: Saulo Queiroz, João P. Vilela, Edmundo Monteiro
- **Copyright**: Copyright © 2020 Saulo Queiroz, João P. Vilela, Edmundo Monteiro (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.07497 (`arXiv:2012.07497v1`); DOI:
  https://doi.org/10.1109/ACCESS.2022.3210519; arXiv eess.SP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, straight-line algebraic circuits, algorithms, lemmas, corollaries, and analytical
setup counts in `arXiv:2012.07497v1` are formalized inside `namespace Papers.arxiv_2012_07497`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, zero external megatheorems, and zero open-conjecture hypotheses:

- **Asymptotic and straight-line circuit models of DFT complexity**: In Section II, the paper notes
  that superlinear lower bounds for the discrete Fourier transform remain open in unrestricted
  computational models while invoking the $\Omega(N)$ input-read lower bound (`pdft.tex`,
  lines 380–385 and 586–591). We formalize both:
  1. general asymptotic forms on complexity functions $T_{\mathrm{DFT}} \colon \mathbb{N} \to
     \mathbb{R}$ satisfying `(fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT`, and
  2. unconditional straight-line algebraic circuit theorems over $\mathbb{C}$ (`ArithCircuit N`)
     proving `N ≤ C.inputReads` for all $N \ge 1$ and `N ≤ 2 * C.size` for all $N \ge 2$ whenever
     `C` computes `dftFin N` or `unnormalizedIDFTFin N`, thereby discharging the $\Omega(N)$
     hypothesis unconditionally for circuit input-read and gate-count complexities.
- **Empirical CPU runtime plots and tables**: Section IV (`pdft.tex`, lines 982–1205) and
  Appendix A (`pdft.tex`, lines 1278–1428, Tables 2 and 3 and Figs. 3 and 5–8) report empirical
  wall-clock execution times and throughput measurements of the *Numerical Recipes* C++ FFT
  implementation alongside the authors' C++ PDFT implementation on a 1.8 GHz Intel Core i7-4500U
  processor with 8 GB RAM. Hardware wall-clock measurements are empirical benchmarks rather than
  mathematical propositions; every analytical formula, instruction-count bound (`1920`, `23040`,
  `245760`), remainder adjustment (`N - (N mod 3)`), and subcarrier setup count (`250001`,
  `166667`, `125001`, `100001` vs. `3` powers of two in `[100000, 600000]`) stated in Sections III
  and IV is proved in `MultiplierlessPDFT.lean`.

## Module Map

### Shared `PaperLib` Fourier Prerequisites

- `PaperLib/Analysis/Fourier/BlockDFT.lean`: Vector-block slicing and joining
  (`ZMod.blockSlice`, `ZMod.blockJoin`) along Mathlib's `finProdFinEquiv: Fin L × Fin M ≃
  Fin (L * M)`, fiberwise transforms `ZMod.blockDFT`, `ZMod.blockIDFT`, and
  `ZMod.blockUnnormalizedIDFT` on `Fin (L * M) → E`, exact round-trip inversion, blockwise
  Parseval–Plancherel identities, $L = 1$ identity and $L = 2$ butterfly specializations, and an
  explicit $N = 6$ non-power-of-two witness.
- `PaperLib/Analysis/Fourier/RadixTwoDecimation.lean`: Even and odd subsequence extraction
  (`ZMod.evenSubsignal`, `ZMod.oddSubsignal`) on `ZMod (2 * M) → E`, exact radix-2
  Danielson–Lanczos butterfly decompositions for `ZMod.dft` and `ZMod.dft.symm`, explicit
  `Finset.range M` exponential sums, and a four-point unit-impulse witness.

### Paper Modules (`Papers/arxiv_2012_07497.lean` & `Papers/arxiv_2012_07497/`)

- `Papers/arxiv_2012_07497/Defs.lean`: Finite-signal DFT `dftFin` and unnormalized IDFT
  `unnormalizedIDFTFin` backed by `ZMod.dft` and `ZMod.dft.symm`, explicit `Finset.range N`
  exponential-sum formulas, exact $N^{-1}$ inversion, OFDM bit load `ofdmSymbolBits`,
  spectro-computational throughput `scThroughput` and `scThroughputConst`, scalability predicates
  `IsSCScalable` and `NonNullifyingSC`, bandwidth `ofdmBandwidth`, Nyquist sampling interval
  `nyquistInterval`, symbol duration `ofdmSymbolDuration`, and `NyquistFourierTradeoff`.
- `Papers/arxiv_2012_07497/Circuits.lean`: Acyclic straight-line algebraic circuits over
  $\mathbb{C}$ (`ArithWire`, `ArithGate`, `ArithCircuit`), evaluation `ArithCircuit.eval`, gate and
  read counters (`mulCount`, `addCount`, `subCount`, `referencedInputs`, `inputReads`), and
  unconditional lower bounds `inputReads_ge_of_eval_eq_dftFin`,
  `inputReads_ge_of_eval_eq_unnormalizedIDFTFin`, and `two_mul_size_ge_of_eval_eq_dftFin`.
- `Papers/arxiv_2012_07497/SpectroComputational.lean`: Subsection II-A — direct $O(N^2)$ DFT
  circuit `naiveDFTCircuit` (`mulCount = N * N`, `size = 2 * (N * N)`), Definition 1 and Lemma 1
  (`isBigO_id_of_nonNullifyingSC`, `isTheta_id_of_nonNullifyingSC`, `IsSCScalable.isTheta_id`,
  `tendsto_scThroughputConst_zero_of_not_isTheta`, and unconditional circuit theorems
  `isTheta_circuitInputReadComplexity_of_nonNullifyingSC` and
  `isTheta_circuitGateComplexity_of_nonNullifyingSC`), and the unbounded-SNR Karatsuba exponent
  ($0.584 < \log_2 3 - 1 < 0.585$) and $O(N / (\log_2 N)^{\log_2 3 - 1})$ complexity bound.
- `Papers/arxiv_2012_07497/NyquistTradeoff.lean`: Subsections II-B and II-C — Danielson–Lanczos
  butterfly identities on `dftFin` (`dftFin_two_mul_lt`, `dftFin_two_mul_add`), Cooley–Tukey
  radix-2 recurrence upper bounds (`cooleyTukey_recurrence_le`,
  `cooleyTukey_recurrence_isBigO_two_pow_mul`), Corollary 1 (`tendsto_scThroughputConst_zero_of_fft_lower`,
  `tendsto_scThroughputConst_two_pow_zero_of_fft_lower`,
  `tendsto_scThroughput_zero_of_fft_unbounded_snr`,
  `strictAntiOn_scThroughputConst_fftModelComplexity`), Definition 2, Lemma 2
  (`isBigO_one_of_nyquist_deadline`), Corollary 2 (`not_nyquist_deadline_of_omega_id`,
  `not_nyquist_deadline_circuitInputReads`, `not_nyquist_deadline_circuitGates`), and joint
  satisfiability witness `spectroComputational_ofdm_witness`.
- `Papers/arxiv_2012_07497/ParameterizedDFT.lean`: Subsections III-A–III-C — V-OFDM vector-block
  identities (`blockSlice_natCast_eq_finProdFinEquiv`,
  `blockSlice_blockUnnormalizedIDFT_eq_sum_fin`, `blockSlice_blockIDFT_eq_inv_smul_sum_fin`,
  `blockSlice_blockDFT_eq_sum_fin`), imperative triple-loop semantics of Algorithm 1 (`pdftInitLoop`,
  `pdftStep`, `pdftRun`, `pdftRun_eq_blockUnnormalizedIDFT`, `pdftLoopIterations_eq`), explicit
  straight-line circuit `pdftCircuit` (`mulCount = M * L ^ 2`, `addCount = M * L ^ 2`), and Lemma 3
  (`tendsto_vofdm_scThroughput_atTop`, `isSCScalable_pdftMulComplexity`,
  `nonNullifyingSC_pdftMulComplexity`, `nonNullifyingSC_of_isTheta_const`,
  `nonNullifyingSC_of_eventually_bdd_parameter`).
- `Papers/arxiv_2012_07497/MultiplierlessPDFT.lean`: Subsection III-D and Section IV — $L = 1$
  single-block identity (`pdft_one_eq_self`), $L = 2$ transmitter-receiver symmetry
  (`blockDFT_two_eq_blockUnnormalizedIDFT`, `blockSlice_two_butterflies`), multiplierless circuit
  `multiplierlessPDFTCircuit` (`mulCount = 0`, `addCount = M`, `subCount = M`, `size = 2 * M`),
  multiplication-count vs. total-gate Nyquist deadline dichotomy
  (`multiplierlessPDFT_mul_meets_symbolDuration`, `multiplierlessPDFT_size_violates_symbolDuration`),
  non-power-of-two $L = 3, N = 156$ witness (`vofdm_flexible_numerology_156`), Cooley–Tukey
  standard instruction counts (`cooleyTukeyMinOps_standards`), and symbolic divisibility setup
  counts (`card_Icc_filter_dvd`, `pdft_setup_counts_100k_600k`, `fft_power_of_two_setups_100k_600k`).
- `Papers/arxiv_2012_07497.lean`: Top-level umbrella module re-exporting all six submodules.
