# Formalization of Arslan, "A New Approach to a Theorem of Eng" (`arXiv:2001.04022v1`)

Lean 4 formalization of Hasan Arslan, *A New Approach to a Theorem of Eng* (`arXiv:2001.04022v1`), proving Eng's `-1`-phenomenon theorem for finite Coxeter groups and all section results in `main.tex`.

## Formalization Notes

Source: Hasan Arslan, *A New Approach to a Theorem of Eng*, `arXiv:2001.04022v1` (`main.tex`).

### 1. Proof Step in Lemma 2.3 (Tan's Lemma, `main.tex:133--135`)

In Section 2 (`main.tex:130--135`), after stating Lemma 2.3 ($I \subseteq J \subseteq S \implies W_J = X_I^J W_I$ and $D_{SI} = D_{SJ} D_{JI}$) and recalling the Bergeron--Bergeron--Howlett--Taylor factorization $x_I = x_J x_I^J$ (`minimalCosetSum_eq_mul_subMinimalCosetSum`), the proof writes:
$$\Phi(x_I) = \Phi(x_J)\Phi(x_I^J).$$

Solomon's homomorphism $\Phi : \Sigma(W) \to \mathbb{Q}\mathrm{Irr}(W)$ is only defined on Solomon's descent algebra $\Sigma(W)$, whereas the relative minimal coset sum $x_I^J = \sum_{w \in X_I^J} w$ does not in general belong to $\Sigma(W)$, and $\Phi$ does not extend to an algebra homomorphism on the full group algebra $\mathbb{Q}[W]$.

- **Compiling counterexample**: `Papers.arxiv_2001_04022.tan_proof_step_counterexample` (supported by `CoxeterSystem.permThree_subMinimalCosetSum_not_mem_descentAlgebra` and `CoxeterSystem.permThree_no_solomonHom_extension`) proves for $W = S_3$ (`TauCeti.permCoxeterSystem 3`) with $I = \emptyset \subseteq J = \{0\}$ that
  $$x_\emptyset^{\{0\}} = 1 + s_0 \notin \Sigma(S_3)$$
  and that no $\mathbb{Q}$-algebra homomorphism $\Psi : \mathbb{Q}[S_3] \to \mathbb{Q}\mathrm{Irr}(S_3)$ agrees with $\Phi$ on $\Sigma(S_3)$.
- **Formalized proof**: Tan's identity $D_{S,I} = D_{S,J} D_{J,I}$ (`Papers.arxiv_2001_04022.tan_signedCount_mul`) remains true as stated and is proved unconditionally under standard Lean axioms by applying the globally defined sign-character algebra homomorphism `cs.signAlgHom ℤ : ℤ[W] →ₐ[ℤ] ℤ` to the factorization $x_I = x_J x_I^J$.

## Source & Attribution

- **Title**: *A New Approach to a Theorem of Eng*
- **Author(s)**: Hasan Arslan
- **Copyright**: Copyright © 2020 Hasan Arslan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.04022v1 (`arXiv:2001.04022v1`); arXiv math.RT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2001_04022` formalize the results of `arXiv:2001.04022v1` — **Theorem 1.1 (Eng's theorem), Corollary 2.1, and the Type-$B_n$ example** (`eng_theorem`, `parabolicSignedCount_eq_solomonHom_longestElement`, `parabolicSignedCount_eq_card_fixedMinimalCosetRep`, `parabolicSignedCount_eq_of_isParabolicConj`, `proper_signedCount_eq_zero_of_longestElement_central`, `typeB_proper_signedCount_eq_zero`, `typeB_alternating_signedCount_sum`, `typeB_two_witness`, building on `PaperLib/GroupTheory/Coxeter/DescentAlgebraSymmetry.lean`), together with **Tan's relation** (`parabolicSignedCount_eq_sum`), the **Steinberg-character identity** (`sum_neg_one_pow_indTrivialCharacter_eq_signCharacter`), **Corollary 2.2** (`sum_neg_one_pow_card_mul_signedCount`), **Lemma 2.3** (`tan_parabolic_factorization`, `minimalCosetSum_eq_mul_subMinimalCosetSum`, `tan_signedCount_mul`), and **Corollary 2.4** (`sum_neg_one_pow_length_eq_zero`, `fintype_sum_neg_one_pow_length_eq_zero`):

- **Positive rank hypothesis on Corollary 2.4**: Following standard convention, Corollary 2.4 requires a nonempty simple-reflection index set `[Nonempty B]`; at rank `0` the alternating sum equals `1` (witnessed by `rankZero_signedCount_witness`).
- **Proof-step note on Lemma 2.3 (Tan's lemma)**: See `## Formalization Notes` for the correction replacing `Φ(x_I) = Φ(x_J) Φ(x_I^J)` (since `x_I^J ∉ Σ(W)` in general, witnessed on `S_3` by `tan_proof_step_counterexample`) with evaluation of the global sign-character algebra homomorphism `cs.signAlgHom ℤ`.

## Module Map

### Paper Modules (`Papers/arxiv-2001.04022/`)

- `Papers/arxiv-2001.04022.lean`: Umbrella entry module re-exporting `DescentPairing` and `Applications`.
- `Papers/arxiv-2001.04022/DescentPairing.lean`:
  - `evenMinimalCosetCard` (`P_J`), `oddMinimalCosetCard` (`N_J`), `parabolicSignedCount` (`D_J := P_J - N_J`).
  - `parabolicSignedCount_eq_sum`: Tan's alternating-sum formula `D_J = ∑_{w ∈ X_J} (-1)^{ℓ(w)}`.
  - `sum_neg_one_pow_indTrivialCharacter_eq_signCharacter`: Steinberg-character identity `∑_{J ⊆ S} (-1)^{|J|} Ind_{W_J}^W 1 = ε`.
  - `eng_theorem` (Theorem 1.1), `parabolicSignedCount_eq_solomonHom_longestElement` (`D_J = Φ(x_J)(w_0)`), and `parabolicSignedCount_eq_card_fixedMinimalCosetRep`.
  - `parabolicSignedCount_eq_of_isParabolicConj` (Corollary 2.1): `I ∼_W J → D_I = D_J`.
  - `sum_neg_one_pow_card_mul_signedCount` (Corollary 2.2): `∑_{J ⊆ S} (-1)^{|J|} D_J = (-1)^{|T|}`.
- `Papers/arxiv-2001.04022/Applications.lean`:
  - Type-$B_n$ example on `SignedPerm.coxeterSystem n`: `signedPerm_longestElement_eq`, `signedPerm_longestElement_mem_center`, `proper_signedCount_eq_zero_of_longestElement_central`, `typeB_proper_signedCount_eq_zero`, `typeB_alternating_signedCount_sum`, and the `B_2` witness `typeB_two_witness`.
  - Lemma 2.3 (Tan's lemma): `subMinimalCosetSet` (`X_I^J`), `subMinimalCosetFinset`, `subMinimalCosetSum` (`x_I^J`), `tan_parabolic_factorization` (`W_J = X_I^J W_I`), `minimalCosetSum_eq_mul_subMinimalCosetSum` (`x_I = x_J x_I^J`), `relativeParabolicSignedCount_eq_parabolicSignedCount`, and `tan_signedCount_mul` (`D_{S, I} = D_{S, J} D_{J, I}`).
  - Corollary 2.4: `indTrivialCharacter_empty_eq_ite`, `sum_neg_one_pow_length_eq_zero`, `fintype_sum_neg_one_pow_length_eq_zero`, and `rankZero_signedCount_witness`.
  - `tan_proof_step_counterexample`: explicit counterexample on `Equiv.Perm (Fin 3)` showing `x_∅^{{0}} = 1 + s_0 ∉ Σ(S_3)` and non-extendability of `Φ`.

### Supporting Reusable Modules (`PaperLib/GroupTheory/Coxeter/`)

- `PaperLib/GroupTheory/Coxeter/DescentAlgebra.lean`: Right ascent classes `Y_I`, minimal coset sums `x_J`, Möbius inversion with `y_I`, Solomon's Mackey formula, and `CoxeterSystem.descentAlgebra` `Σ(W)` with bases `{x_J}` and `{y_I}`.
- `PaperLib/GroupTheory/Coxeter/DescentCharacterMap.lean`: `Group.rationalCharacterAlgebra`, `CoxeterSystem.signCharacter`, `CoxeterSystem.signAlgHom`, `CoxeterSystem.indTrivialCharacter`, `CoxeterSystem.solomonHom` (`Φ`), `solomonHom_longestElement` (`Φ(w_0) = ε`), and parabolic-conjugacy invariance `solomonHom_minimalCosetSum_eq_of_isParabolicConj`.
- `PaperLib/GroupTheory/Coxeter/DescentAlgebraSymmetry.lean`: Blessenohl--Hohlweg--Schocker symmetry `bhs_solomonHom_symmetry` and its immediate corollaries, together with base cases (under standard Lean axioms) and `S_3` sharpness counterexamples.
