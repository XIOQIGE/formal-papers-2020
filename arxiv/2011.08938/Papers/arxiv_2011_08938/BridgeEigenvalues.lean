module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
Thomas Michael Keller, and Dawei Shen, "The Adjacency Spectra of Some Families of Minimally
Connected Prime Graphs", arXiv:2011.08938, https://arxiv.org/abs/2011.08938.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08938.Graphs
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.Nosal
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Adjacency Spectra of Complete Bridge Graphs (`arxiv-2011.08938`)

Formalization of Section 3 of Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller,
and Dawei Shen, *The Adjacency Spectra of Some Families of Minimally Connected Prime Graphs*
(`arXiv:2011.08938`, https://arxiv.org/abs/2011.08938):

1. **General spectral lemmas**: Perron–Frobenius theorem for entrywise strictly positive real
   matrices (`perron_frobenius_pos`) and the rank-nullity eigenvalue multiplicity formula
   `G.eigenvalueMultiplicity lam = |V| - rank (lam • I - A(G))`
   (`eigenvalueMultiplicity_eq_card_sub_rank`).
2. **Eigenvalue `-1` and remaining-eigenvalue invariants of `B_{m,n}`**: exact multiplicity
   `m + n - 4` of `-1` (`eigenvalueMultiplicity_completeBridgeGraph_neg_one`,
   `eigenvalueMultiplicity_completeBridgeGraph_neg_one_of_pair`), `rank (I + A(B_{m,n})) = 4`,
   and the sum `m + n - 4` and product `m + n - 3` of the four non-`-1` eigenvalues.
3. **Largest-eigenvalue bounds for `B_{m,n}`**: `m - 1 ≤ λ₁ ≤ m` for `n ≤ m`, sharpened to
   `m - (1 - 1 / m) ≤ λ₁ ≤ m` when `m = n`.
4. **Characteristic polynomial and ordered spectrum of `B_{m,m-1}` (`m > 2`)**: the cubic factor
   `bridgeCubicPoly`, the complete factorization of `χ(A(B_{m,m-1}))`, intermediate value
   theorem localization of the three cubic roots `θ₁ > m - 2 > 0 > θ₂ > -1 > θ₃`, exact
   multiplicities and ordered eigenvalue sequence `G.adjEigenvalues`, identification of
   `λ₂ = m - 2`, and bounds `-3 ≤ λ^*_3 + λ^*_4 ≤ -2` and `2 / m ≤ λ^*_3 * λ^*_4 ≤ 2 / (m - 1)`.

## Main declarations

- **General spectral lemmas**: `perron_frobenius_pos`, `eigenvalueMultiplicity_eq_card_sub_rank`.
- **Eigenvalue `-1` of `B_{m,n}` & remaining four eigenvalues**:
  `eigenvalueMultiplicity_completeBridgeGraph_neg_one`,
  `eigenvalueMultiplicity_completeBridgeGraph_neg_one_of_pair`,
  `rank_one_add_adjMatrix_completeBridgeGraph`,
  `sum_spectrumMultiset_sub_neg_one_completeBridgeGraph`,
  `prod_spectrumMultiset_sub_neg_one_completeBridgeGraph`,
  `prod_sub_sum_spectrumMultiset_sub_neg_one_completeBridgeGraph`.
- **Largest eigenvalue bounds**: `adjEigenvalues_zero_completeBridgeGraph_bounds`,
  `adjEigenvalues_zero_completeBridgeGraph_eq_bounds`.
- **Spectrum of `B_{m,m-1}`**: `bridgeCubicPoly`, `bridgeCubicPoly_def`,
  `bridgeCubicPoly_eval`, `bridgeCubicPoly_monic`, `bridgeCubicPoly_natDegree`,
  `bridgeCubicPoly_ne_zero`, `bridgeCubicPoly_map`,
  `charpoly_adjMatrix_completeBridgeGraph_pred`, `exists_roots_bridgeCubicPoly`,
  `spectrum_completeBridgeGraph_pred`, `adjEigenvalues_one_completeBridgeGraph_pred`,
  `bounds_lambda_three_four_completeBridgeGraph_pred`.
- **Concrete witnesses**: `charpoly_adjMatrix_completeBridgeGraph_three_two`,
  `eigenvalueMultiplicity_completeBridgeGraph_three_two_neg_one`,
  `adjEigenvalues_one_completeBridgeGraph_three_two`,
  `charpoly_adjMatrix_completeBridgeGraph_four_three`.

## Source correspondence

Corresponds to Section 3 ( through the ordered spectrum theorem) of
`arXiv:2011.08938`:
- : `perron_frobenius_pos`.
- : `eigenvalueMultiplicity_eq_card_sub_rank`.
-  and remaining-eigenvalue equations:
  `eigenvalueMultiplicity_completeBridgeGraph_neg_one`,
  `eigenvalueMultiplicity_completeBridgeGraph_neg_one_of_pair`,
  `rank_one_add_adjMatrix_completeBridgeGraph`,
  `sum_spectrumMultiset_sub_neg_one_completeBridgeGraph`,
  `prod_spectrumMultiset_sub_neg_one_completeBridgeGraph`,
  `prod_sub_sum_spectrumMultiset_sub_neg_one_completeBridgeGraph`.
- : `adjEigenvalues_zero_completeBridgeGraph_bounds`,
  `adjEigenvalues_zero_completeBridgeGraph_eq_bounds`.
- : `adjEigenvalues_one_completeBridgeGraph_pred`.
- :
  `bounds_lambda_three_four_completeBridgeGraph_pred`.
- : `bridgeCubicPoly`,
  `charpoly_adjMatrix_completeBridgeGraph_pred`.
- Section 3 ordered cubic roots and full spectrum of $B_{m,m-1}$:
  `exists_roots_bridgeCubicPoly`, `spectrum_completeBridgeGraph_pred`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph Matrix
open scoped Matrix Polynomial

namespace Papers.arxiv_2011_08938

/-- **Perron–Frobenius theorem for positive matrices**: every entrywise strictly positive real
square matrix on a nonempty finite index type admits a strictly positive simple eigenvalue `λ₁`
that strictly dominates the modulus of every other complex (and real) eigenvalue. -/
theorem perron_frobenius_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (hA : ∀ i j, 0 < A i j) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧ A.charpoly.rootMultiplicity lam₁ = 1 ∧
      (∀ μ : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofRealHom) → μ ≠ (lam₁ : ℂ) → ‖μ‖ < lam₁) ∧
      (∀ r : ℝ, r ∈ spectrum ℝ A → r ≤ lam₁ ∧ (r ≠ lam₁ → |r| < lam₁)) := by
  obtain ⟨lam₁, hlam₁_pos, v, hv_pos, hAv⟩ := exists_mulVec_eq_smul_of_pos hA
  have hprim : A.IsPrimitive := ⟨fun i j ↦ (hA i j).le, 1, one_pos, by simpa using hA⟩
  have hirr : A.IsIrreducible := hprim.isIrreducible
  have hmult : A.charpoly.rootMultiplicity lam₁ = 1 :=
    hirr.rootMultiplicity_charpoly_eq_one hv_pos hAv
  have hspecC :
      ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofRealHom) → μ ≠ (lam₁ : ℂ) → ‖μ‖ < lam₁ := by
    intro μ hμ hne
    have hμ' : μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ) : Matrix V V ℂ) := by
      simpa [show (A.map ((↑) : ℝ → ℂ) : Matrix V V ℂ) = A.map Complex.ofRealHom from
        by ext; simp] using hμ
    exact hprim.norm_lt_of_mem_spectrum hv_pos hAv hμ' hne
  refine ⟨lam₁, hlam₁_pos, hmult, hspecC, fun r hr ↦ ?_⟩
  rcases eq_or_ne r lam₁ with rfl | hne
  · exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  · obtain ⟨w, hw_ne, hAw⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
    let z : V → ℂ := fun i ↦ (w i : ℂ)
    have hz_ne : z ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
      exact Function.ne_iff.mpr ⟨i, by simpa [z] using hi⟩
    have hAz : (A.map Complex.ofRealHom : Matrix V V ℂ) *ᵥ z = (r : ℂ) • z := by
      ext i
      simpa [z, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAw i)
    have hrC : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz_ne, hAz⟩
    have hlt : |r| < lam₁ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        hspecC (r : ℂ) hrC (Complex.ofReal_inj.ne.mpr hne)
    exact ⟨(le_abs_self r).trans hlt.le, fun _ ↦ hlt⟩

/-! ### 1. Eigenvalue Multiplicity via Matrix Rank -/

section RankMultiplicity

/-- For any finite simple graph `G` and real scalar `lam`, the multiplicity of `lam` as an
adjacency eigenvalue of `G` equals `|V| - rank (lam • I - A(G))`. -/
theorem eigenvalueMultiplicity_eq_card_sub_rank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    G.eigenvalueMultiplicity lam =
      Fintype.card V - (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank := by
  let M : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    Matrix.toLin (Pi.basisFun ℝ V) (Pi.basisFun ℝ V) M
  have hrank : M.rank = Module.finrank ℝ (LinearMap.range T) :=
    Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℝ V) (Pi.basisFun ℝ V)
  have hker : LinearMap.ker T = G.eigenspace lam := by
    ext v
    rw [LinearMap.mem_ker, G.mem_eigenspace_iff]
    have hTv : T v = lam • v - G.adjMatrix ℝ *ᵥ v := by
      change (Matrix.toLin (Pi.basisFun ℝ V) (Pi.basisFun ℝ V) M) v = _
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
      simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hTv, sub_eq_zero, eq_comm]
  have hdim := LinearMap.finrank_range_add_finrank_ker T
  rw [← hrank, hker, G.finrank_eigenspace_eq_eigenvalueMultiplicity lam,
    Module.finrank_pi ℝ] at hdim
  dsimp only [M] at hdim
  omega

end RankMultiplicity

/-! ### 2. Multiplicity of `-1` and Remaining Eigenvalues for `B_{m,n}` -/

section NegOneMultiplicity

private noncomputable def bridgeRemainingPoly (m n : ℕ) : ℝ[X] :=
  (Polynomial.X - ((m - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1) *
      ((Polynomial.X - ((n - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1)) -
    (Polynomial.X - ((m - 2 : ℕ) : ℝ[X])) * (Polynomial.X - ((n - 2 : ℕ) : ℝ[X]))

private lemma bridgeRemainingPoly_eval_neg_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (bridgeRemainingPoly m n).eval (-1) = -(((m : ℝ) - 1) * ((n : ℝ) - 1)) := by
  rw [bridgeRemainingPoly]
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm]; norm_num
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_natCast]
  rw [hm2, hn2]
  ring

private lemma bridgeRemainingPoly_ne_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    bridgeRemainingPoly m n ≠ 0 := by
  intro h0
  have hev := bridgeRemainingPoly_eval_neg_one hm hn
  rw [h0, Polynomial.eval_zero] at hev
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith

private lemma bridgeRemainingPoly_monic (m n : ℕ) : (bridgeRemainingPoly m n).Monic := by
  rw [bridgeRemainingPoly]
  have h1 : (Polynomial.X - ((m - 1 : ℕ) : ℝ[X])).Monic := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.monic_X_sub_C ((m - 1 : ℕ) : ℝ)
  have h2 : (Polynomial.X + 1 : ℝ[X]).Monic := by
    simpa using Polynomial.monic_X_sub_C (-1 : ℝ)
  have h3 : (Polynomial.X - ((n - 1 : ℕ) : ℝ[X])).Monic := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.monic_X_sub_C ((n - 1 : ℕ) : ℝ)
  have hA : ((Polynomial.X - ((m - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1) *
      ((Polynomial.X - ((n - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1))).Monic :=
    ((h1.mul h2).mul (h3.mul h2))
  have hX1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
  have hd1 : (Polynomial.X - ((m - 1 : ℕ) : ℝ[X])).degree = 1 := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.degree_X_sub_C ((m - 1 : ℕ) : ℝ)
  have hd2 : (Polynomial.X + 1 : ℝ[X]).degree = 1 := by
    rw [hX1, Polynomial.degree_X_sub_C]
  have hd3 : (Polynomial.X - ((n - 1 : ℕ) : ℝ[X])).degree = 1 := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.degree_X_sub_C ((n - 1 : ℕ) : ℝ)
  have hdegA :
      ((Polynomial.X - ((m - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1) *
        ((Polynomial.X - ((n - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1))).degree = 4 := by
    rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_mul, hd1, hd2, hd3]
    norm_num
  have hdegB :
      ((Polynomial.X - ((m - 2 : ℕ) : ℝ[X])) *
        (Polynomial.X - ((n - 2 : ℕ) : ℝ[X]))).degree ≤ 2 := by
    refine le_trans (Polynomial.degree_mul_le _ _) ?_
    have hdb1 : (Polynomial.X - ((m - 2 : ℕ) : ℝ[X])).degree = 1 := by
      simpa [Polynomial.C_eq_natCast] using Polynomial.degree_X_sub_C ((m - 2 : ℕ) : ℝ)
    have hdb2 : (Polynomial.X - ((n - 2 : ℕ) : ℝ[X])).degree = 1 := by
      simpa [Polynomial.C_eq_natCast] using Polynomial.degree_X_sub_C ((n - 2 : ℕ) : ℝ)
    rw [hdb1, hdb2]
    norm_num
  refine hA.sub_of_left (lt_of_le_of_lt hdegB ?_)
  rw [hdegA]
  exact WithBot.coe_lt_coe.mpr (by decide)

private lemma bridgeRemainingPoly_natDegree (m n : ℕ) :
    (bridgeRemainingPoly m n).natDegree = 4 := by
  rw [bridgeRemainingPoly]
  have h1 : (Polynomial.X - ((m - 1 : ℕ) : ℝ[X])).Monic := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.monic_X_sub_C ((m - 1 : ℕ) : ℝ)
  have h2 : (Polynomial.X + 1 : ℝ[X]).Monic := by
    simpa using Polynomial.monic_X_sub_C (-1 : ℝ)
  have h3 : (Polynomial.X - ((n - 1 : ℕ) : ℝ[X])).Monic := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.monic_X_sub_C ((n - 1 : ℕ) : ℝ)
  have hnd1 : (Polynomial.X - ((m - 1 : ℕ) : ℝ[X])).natDegree = 1 := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.natDegree_X_sub_C ((m - 1 : ℕ) : ℝ)
  have hnd2 : (Polynomial.X + 1 : ℝ[X]).natDegree = 1 := by
    simp
  have hnd3 : (Polynomial.X - ((n - 1 : ℕ) : ℝ[X])).natDegree = 1 := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.natDegree_X_sub_C ((n - 1 : ℕ) : ℝ)
  have hndA :
      ((Polynomial.X - ((m - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1) *
        ((Polynomial.X - ((n - 1 : ℕ) : ℝ[X])) * (Polynomial.X + 1))).natDegree = 4 := by
    rw [(h1.mul h2).natDegree_mul' (h3.mul h2).ne_zero, h1.natDegree_mul' h2.ne_zero,
      h3.natDegree_mul' h2.ne_zero, hnd1, hnd2, hnd3]
  have hndB :
      ((Polynomial.X - ((m - 2 : ℕ) : ℝ[X])) *
        (Polynomial.X - ((n - 2 : ℕ) : ℝ[X]))).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hd1 : (Polynomial.X - ((m - 2 : ℕ) : ℝ[X])).natDegree = 1 := by
      simpa [Polynomial.C_eq_natCast] using Polynomial.natDegree_X_sub_C ((m - 2 : ℕ) : ℝ)
    have hd2 : (Polynomial.X - ((n - 2 : ℕ) : ℝ[X])).natDegree = 1 := by
      simpa [Polynomial.C_eq_natCast] using Polynomial.natDegree_X_sub_C ((n - 2 : ℕ) : ℝ)
    rw [hd1, hd2]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt hndB (by omega)), hndA]

private lemma charpoly_completeBridgeGraph_eq_pow_mul_remaining {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((completeBridgeGraph m n (by omega) (by omega)).adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (m + n - 4) * bridgeRemainingPoly m n := by
  rw [charpoly_adjMatrix_completeBridgeGraph_of_two_le hm hn ℝ, bridgeRemainingPoly]

private lemma spectrumMultiset_completeBridgeGraph_eq_replicate_add_roots {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (completeBridgeGraph m n (by omega) (by omega)).spectrumMultiset =
      Multiset.replicate (m + n - 4) (-1 : ℝ) + (bridgeRemainingPoly m n).roots := by
  have hX1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
  have hpow_ne : (Polynomial.X + 1 : ℝ[X]) ^ (m + n - 4) ≠ 0 :=
    (hX1 ▸ Polynomial.monic_X_sub_C (-1 : ℝ) |>.pow (m + n - 4)).ne_zero
  rw [spectrumMultiset_def, charpoly_completeBridgeGraph_eq_pow_mul_remaining hm hn,
    Polynomial.roots_mul (mul_ne_zero hpow_ne (bridgeRemainingPoly_ne_zero hm hn)),
    hX1, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Whenever `2 ≤ m` and `2 ≤ n`, `-1` is an adjacency eigenvalue of `completeBridgeGraph m n`
with algebraic (and geometric) multiplicity `m + n - 4`. -/
theorem eigenvalueMultiplicity_completeBridgeGraph_neg_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (completeBridgeGraph m n (by omega) (by omega)).eigenvalueMultiplicity (-1) =
      m + n - 4 := by
  have hX1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
  have hpow_ne : (Polynomial.X + 1 : ℝ[X]) ^ (m + n - 4) ≠ 0 :=
    (hX1 ▸ Polynomial.monic_X_sub_C (-1 : ℝ) |>.pow (m + n - 4)).ne_zero
  have hrem_rm : (bridgeRemainingPoly m n).rootMultiplicity (-1) = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    rw [Polynomial.IsRoot.def, bridgeRemainingPoly_eval_neg_one hm hn]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    nlinarith
  rw [eigenvalueMultiplicity_def, spectrumMultiset_def, Polynomial.count_roots,
    charpoly_completeBridgeGraph_eq_pow_mul_remaining hm hn,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne (bridgeRemainingPoly_ne_zero hm hn)),
    hX1, Polynomial.rootMultiplicity_X_sub_C_pow, hrem_rm, add_zero]

/-- For every admissible complete bridge pair `(m, n)` with `4 < m + n`, the eigenvalue `-1` of
`completeBridgeGraph m n` has multiplicity `m + n - 4`. -/
theorem eigenvalueMultiplicity_completeBridgeGraph_neg_one_of_pair {m n : ℕ}
    (hpair : IsMinimallyConnectedBridgePair m n) (h4 : 4 < m + n) :
    (completeBridgeGraph m n hpair.one_le_left hpair.one_le_right).eigenvalueMultiplicity
      (-1) = m + n - 4 :=
  eigenvalueMultiplicity_completeBridgeGraph_neg_one
    (le_trans (by decide) (hpair.three_le_left_of_four_lt_add h4))
    (hpair.two_le_of_four_lt_add h4)

/-- Whenever `2 ≤ m` and `2 ≤ n`, the matrix `I + A(B_{m,n})` over `ℝ` has rank `4`. -/
theorem rank_one_add_adjMatrix_completeBridgeGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) +
      (completeBridgeGraph m n (by omega) (by omega)).adjMatrix ℝ).rank = 4 := by
  let G := completeBridgeGraph m n (by omega) (by omega)
  have hmult := eigenvalueMultiplicity_eq_card_sub_rank G (-1)
  rw [eigenvalueMultiplicity_completeBridgeGraph_neg_one hm hn, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at hmult
  have hneg :
      ((-1 : ℝ) • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) - G.adjMatrix ℝ).rank =
        ((1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + G.adjMatrix ℝ).rank := by
    rw [show (-1 : ℝ) • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) - G.adjMatrix ℝ =
      -((1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + G.adjMatrix ℝ) by
      ext i j; simp; ring]
    exact Matrix.rank_neg _
  have hle : ((1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + G.adjMatrix ℝ).rank ≤ m + n := by
    simpa [Fintype.card_sum] using
      ((1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + G.adjMatrix ℝ).rank_le_card_width
  rw [hneg] at hmult
  change ((1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + G.adjMatrix ℝ).rank = 4
  omega

/-- For `2 ≤ m` and `2 ≤ n`, removing `m + n - 4` copies of `-1` from the spectrum of
`completeBridgeGraph m n` leaves the `4` remaining eigenvalues with sum `(m : ℝ) + n - 4`. -/
theorem sum_spectrumMultiset_sub_neg_one_completeBridgeGraph {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((completeBridgeGraph m n (by omega) (by omega)).spectrumMultiset -
      Multiset.replicate (m + n - 4) (-1 : ℝ)).sum = (m : ℝ) + n - 4 := by
  let G := completeBridgeGraph m n (by omega) (by omega)
  have hspec := spectrumMultiset_completeBridgeGraph_eq_replicate_add_roots hm hn
  have hsub : G.spectrumMultiset - Multiset.replicate (m + n - 4) (-1 : ℝ) =
      (bridgeRemainingPoly m n).roots := by
    rw [hspec, add_tsub_cancel_left]
  have hsumG : G.spectrumMultiset.sum = 0 := by
    rw [spectrumMultiset_eq_map_adjEigenvalues]
    exact G.sum_adjEigenvalues_eq_zero
  rw [hsub]
  rw [hspec, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_neg_one,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat] at hsumG
  linarith

/-- For `2 ≤ m` and `2 ≤ n`, removing `m + n - 4` copies of `-1` from the spectrum of
`completeBridgeGraph m n` leaves the `4` remaining eigenvalues with product `(m : ℝ) + n - 3`. -/
theorem prod_spectrumMultiset_sub_neg_one_completeBridgeGraph {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((completeBridgeGraph m n (by omega) (by omega)).spectrumMultiset -
      Multiset.replicate (m + n - 4) (-1 : ℝ)).prod = (m : ℝ) + n - 3 := by
  let G := completeBridgeGraph m n (by omega) (by omega)
  have hspec := spectrumMultiset_completeBridgeGraph_eq_replicate_add_roots hm hn
  have hsub : G.spectrumMultiset - Multiset.replicate (m + n - 4) (-1 : ℝ) =
      (bridgeRemainingPoly m n).roots := by
    rw [hspec, add_tsub_cancel_left]
  have hsplitsG : ((G.adjMatrix ℝ).charpoly).Splits := G.isHermitian_adjMatrix_real.splits_charpoly
  rw [charpoly_completeBridgeGraph_eq_pow_mul_remaining hm hn] at hsplitsG
  have hX1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
  have hpow_ne : (Polynomial.X + 1 : ℝ[X]) ^ (m + n - 4) ≠ 0 :=
    (hX1 ▸ Polynomial.monic_X_sub_C (-1 : ℝ) |>.pow (m + n - 4)).ne_zero
  have hsplits : (bridgeRemainingPoly m n).Splits :=
    ((Polynomial.splits_mul hpow_ne (bridgeRemainingPoly_ne_zero hm hn)).mp hsplitsG).2
  have hcoeff := hsplits.coeff_zero_eq_prod_roots_of_monic (bridgeRemainingPoly_monic m n)
  rw [bridgeRemainingPoly_natDegree, show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul,
    Polynomial.coeff_zero_eq_eval_zero] at hcoeff
  have heval0 : (bridgeRemainingPoly m n).eval 0 = (m : ℝ) + n - 3 := by
    rw [bridgeRemainingPoly]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm]; norm_num
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_natCast]
    rw [hm1, hn1, hm2, hn2]
    ring
  rw [hsub, ← hcoeff, heval0]

/-- For `2 ≤ m` and `2 ≤ n`, the four non-`-1` eigenvalues of `completeBridgeGraph m n` satisfy
`∏ λ^*_i - ∑ λ^*_i = 1`. -/
theorem prod_sub_sum_spectrumMultiset_sub_neg_one_completeBridgeGraph {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((completeBridgeGraph m n (by omega) (by omega)).spectrumMultiset -
        Multiset.replicate (m + n - 4) (-1 : ℝ)).prod -
      ((completeBridgeGraph m n (by omega) (by omega)).spectrumMultiset -
        Multiset.replicate (m + n - 4) (-1 : ℝ)).sum = 1 := by
  rw [prod_spectrumMultiset_sub_neg_one_completeBridgeGraph hm hn,
    sum_spectrumMultiset_sub_neg_one_completeBridgeGraph hm hn]
  ring

end NegOneMultiplicity

/-! ### 3. Bounds on the Largest Eigenvalue `λ₁` of `B_{m,n}` -/

section LambdaOneBounds

/-- Whenever `1 ≤ n ≤ m` and `1 ≤ m`, the largest adjacency eigenvalue `λ₁` of
`completeBridgeGraph m n` satisfies `m - 1 ≤ λ₁ ≤ m`. -/
theorem adjEigenvalues_zero_completeBridgeGraph_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hnm : n ≤ m) :
    (m : ℝ) - 1 ≤ (completeBridgeGraph m n hm hn).adjEigenvalues ⟨0, by simp; omega⟩ ∧
      (completeBridgeGraph m n hm hn).adjEigenvalues ⟨0, by simp; omega⟩ ≤ m := by
  let G := completeBridgeGraph m n hm hn
  have hne : Nonempty (Fin m ⊕ Fin n) := ⟨.inl ⟨0, hm⟩⟩
  have hnem : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
  constructor
  · let emb : (⊤ : SimpleGraph (Fin m)) →g G :=
      { toFun := Sum.inl
        map_rel' := fun h ↦ (completeBridgeGraph_adj_inl_inl _ _).mpr h }
    have hle := emb.adjSpectralRadius_le_of_injective Sum.inl_injective
    rwa [adjSpectralRadius_top, Fintype.card_fin] at hle
  · have hle := G.adjSpectralRadius_le_maxDegree
    rwa [maxDegree_completeBridgeGraph hnm] at hle

/-- In the balanced case `m = n` (`1 ≤ m`), the largest adjacency eigenvalue `λ₁` of
`completeBridgeGraph m m` satisfies `m - (1 - 1 / m) ≤ λ₁ ≤ m`. -/
theorem adjEigenvalues_zero_completeBridgeGraph_eq_bounds {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) - (1 - 1 / (m : ℝ)) ≤
        (completeBridgeGraph m m hm hm).adjEigenvalues ⟨0, by simp; omega⟩ ∧
      (completeBridgeGraph m m hm hm).adjEigenvalues ⟨0, by simp; omega⟩ ≤ m := by
  let G := completeBridgeGraph m m hm hm
  have hne : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, hm⟩⟩
  refine ⟨?_, (adjEigenvalues_zero_completeBridgeGraph_bounds hm hm le_rfl).2⟩
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
  have havg := G.avgDegree_le_adjSpectralRadius
  have hsum : (∑ v : Fin m ⊕ Fin m, (G.degree v : ℝ)) =
      2 * ((m : ℝ) * ((m : ℝ) - 1)) + 2 := by
    have hdeg_nat : ∑ v : Fin m ⊕ Fin m, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    rw [card_edgeFinset_completeBridgeGraph] at hdeg_nat
    have hchoose : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hcast : (∑ v : Fin m ⊕ Fin m, (G.degree v : ℝ)) =
        ((2 * (m.choose 2 + m.choose 2 + 1) : ℕ) : ℝ) := by
      exact_mod_cast hdeg_nat
    rw [hcast, show 2 * (m.choose 2 + m.choose 2 + 1) = 2 * (2 * m.choose 2) + 2 by omega,
      hchoose]
    push_cast [Nat.cast_sub hm]
    ring
  have hcard : (Fintype.card (Fin m ⊕ Fin m) : ℝ) = 2 * (m : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq : (∑ v : Fin m ⊕ Fin m, (G.degree v : ℝ)) / Fintype.card (Fin m ⊕ Fin m) =
      (m : ℝ) - (1 - 1 / (m : ℝ)) := by
    rw [hsum, hcard]
    field_simp
    ring
  exact heq ▸ havg

end LambdaOneBounds

/-! ### 4. Characteristic Polynomial and Spectrum of `B_{m, m - 1}` -/

section BridgePredSpectrum

/-- The cubic polynomial `X ^ 3 + (3 - m) * X ^ 2 + (2 - 2 * m) * X - 2` governing the three
irrational eigenvalues of `completeBridgeGraph m (m - 1)` for `m > 2`. -/
noncomputable def bridgeCubicPoly (m : ℕ) (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X ^ 3 + (3 - (m : R[X])) * Polynomial.X ^ 2 +
    (2 - 2 * (m : R[X])) * Polynomial.X - 2

/-- Definitional expansion of `bridgeCubicPoly`. -/
theorem bridgeCubicPoly_def (m : ℕ) (R : Type*) [CommRing R] :
    bridgeCubicPoly m R =
      Polynomial.X ^ 3 + (3 - (m : R[X])) * Polynomial.X ^ 2 +
        (2 - 2 * (m : R[X])) * Polynomial.X - 2 :=
  rfl

@[simp, grind =]
theorem bridgeCubicPoly_eval (m : ℕ) (R : Type*) [CommRing R] (x : R) :
    (bridgeCubicPoly m R).eval x =
      x ^ 3 + (3 - (m : R)) * x ^ 2 + (2 - 2 * (m : R)) * x - 2 := by
  rw [bridgeCubicPoly_def]
  simp

private lemma bridgeCubicPoly_eq_add_C (m : ℕ) (R : Type*) [CommRing R] :
    bridgeCubicPoly m R =
      Polynomial.X ^ 3 +
        (Polynomial.C (3 - (m : R)) * Polynomial.X ^ 2 +
          Polynomial.C (2 - 2 * (m : R)) * Polynomial.X - Polynomial.C 2) := by
  rw [bridgeCubicPoly_def]
  simp only [map_sub, map_mul, map_ofNat, Polynomial.C_eq_natCast]
  ring

/-- Over any commutative ring `R`, `bridgeCubicPoly m R` is monic. -/
theorem bridgeCubicPoly_monic (m : ℕ) (R : Type*) [CommRing R] :
    (bridgeCubicPoly m R).Monic := by
  nontriviality R
  rw [bridgeCubicPoly_eq_add_C]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
  have hdeg3 : (Polynomial.X ^ 3 : R[X]).degree = 3 := by compute_degree!
  rw [hdeg3]
  refine max_lt (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)) ?_ <;>
    compute_degree!

/-- Over any nontrivial commutative ring `R`, `bridgeCubicPoly m R` has degree `3`. -/
theorem bridgeCubicPoly_natDegree (m : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (bridgeCubicPoly m R).natDegree = 3 := by
  rw [bridgeCubicPoly_eq_add_C]
  have hlt :
      (Polynomial.C (3 - (m : R)) * Polynomial.X ^ 2 +
        Polynomial.C (2 - 2 * (m : R)) * Polynomial.X - Polynomial.C 2).natDegree <
        (Polynomial.X ^ 3 : R[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_) <;>
        compute_degree!
    · compute_degree!
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Over any nontrivial commutative ring `R`, `bridgeCubicPoly m R` is nonzero. -/
theorem bridgeCubicPoly_ne_zero (m : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    bridgeCubicPoly m R ≠ 0 :=
  (bridgeCubicPoly_monic m R).ne_zero

@[simp, grind =]
theorem bridgeCubicPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (bridgeCubicPoly m R).map f = bridgeCubicPoly m S := by
  rw [bridgeCubicPoly_def, bridgeCubicPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_natCast, Polynomial.map_ofNat]

/-- Over any commutative ring `R`, for `2 < m`, the monic adjacency characteristic polynomial of
`completeBridgeGraph m (m - 1)` factors as
`bridgeCubicPoly m R * (X - (m - 2)) * (X + 1) ^ (2 * m - 5)`. -/
theorem charpoly_adjMatrix_completeBridgeGraph_pred {m : ℕ} (hm : 2 < m)
    (R : Type*) [CommRing R] :
    ((completeBridgeGraph m (m - 1) (by omega) (by omega)).adjMatrix R).charpoly =
      bridgeCubicPoly m R * (Polynomial.X - ((m : R[X]) - 2)) *
        (Polynomial.X + 1) ^ (2 * m - 5) := by
  rw [charpoly_adjMatrix_completeBridgeGraph_of_two_le (by omega) (by omega) R,
    bridgeCubicPoly_def, show m + (m - 1) - 4 = 2 * m - 5 by omega,
    show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega]
  have hc1 : ((m - 1 : ℕ) : R[X]) = (m : R[X]) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((m - 2 : ℕ) : R[X]) = (m : R[X]) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hc3 : ((m - 3 : ℕ) : R[X]) = (m : R[X]) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hc1, hc2, hc3]
  ring

private lemma exists_strict_roots_bridgeCubicPoly {m : ℕ} (hm : 2 < m) :
    ∃ θ₁ θ₂ θ₃ : ℝ, (m : ℝ) - 1 < θ₁ ∧ θ₁ < m ∧ 0 > θ₂ ∧ θ₂ > -1 ∧ -1 > θ₃ ∧ -2 < θ₃ ∧
      bridgeCubicPoly m ℝ =
        (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
          (Polynomial.X - Polynomial.C θ₃) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  let f : ℝ → ℝ := fun x ↦ (bridgeCubicPoly m ℝ).eval x
  have hf_cont : Continuous f := (bridgeCubicPoly m ℝ).continuous
  have hf_neg2 : f (-2) = -2 := by simp [f]; ring
  have hf_neg1 : f (-1) = (m : ℝ) - 2 := by simp [f]; ring
  have hf_0 : f 0 = -2 := by simp [f]
  have hf_m1 : f ((m : ℝ) - 1) = -2 := by simp [f]; ring
  have hf_m : f m = (m : ℝ) ^ 2 + 2 * (m : ℝ) - 2 := by simp [f]; ring
  have hmem1 : (0 : ℝ) ∈ Set.Ioo (f ((m : ℝ) - 1)) (f m) := by
    rw [hf_m1, hf_m]
    exact ⟨by norm_num, by nlinarith⟩
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
    intermediate_value_Ioo (by linarith : (m : ℝ) - 1 ≤ m) hf_cont.continuousOn hmem1
  have hmem2 : (0 : ℝ) ∈ Set.Ioo (f 0) (f (-1)) := by
    rw [hf_0, hf_neg1]
    exact ⟨by norm_num, by linarith⟩
  obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ :=
    intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0) hf_cont.continuousOn hmem2
  have hmem3 : (0 : ℝ) ∈ Set.Ioo (f (-2)) (f (-1)) := by
    rw [hf_neg2, hf_neg1]
    exact ⟨by norm_num, by linarith⟩
  obtain ⟨θ₃, hθ₃_mem, hθ₃_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) hf_cont.continuousOn hmem3
  have hθ₁_lo : (m : ℝ) - 1 < θ₁ := hθ₁_mem.1
  have hθ₁_hi : θ₁ < m := hθ₁_mem.2
  have hθ₂_lo : -1 < θ₂ := hθ₂_mem.1
  have hθ₂_hi : θ₂ < 0 := hθ₂_mem.2
  have hθ₃_lo : -2 < θ₃ := hθ₃_mem.1
  have hθ₃_hi : θ₃ < -1 := hθ₃_mem.2
  have hne12 : θ₂ - θ₁ ≠ 0 := by linarith
  have hne13 : θ₃ - θ₁ ≠ 0 := by linarith
  have hne23 : θ₃ - θ₂ ≠ 0 := by linarith
  dsimp only [f] at hθ₁_eq hθ₂_eq hθ₃_eq
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr hθ₁_eq)
  have hq₁_root : q₁.IsRoot θ₂ := by
    have hev := congrArg (Polynomial.eval θ₂) hq₁
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hθ₂_eq] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hne12
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_root
  have hq₂_root : q₂.IsRoot θ₃ := by
    have hev := congrArg (Polynomial.eval θ₃) (hq₁.trans (congrArg _ hq₂))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    rw [hθ₃_eq] at hev
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left hne13)).resolve_left hne23
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hq₂_root
  have hfac : bridgeCubicPoly m ℝ =
      (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃) * q₃ := by
    rw [hq₁, hq₂, hq₃]
    ring
  have hlin_monic :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).Monic :=
    ((Polynomial.monic_X_sub_C θ₁).mul (Polynomial.monic_X_sub_C θ₂)).mul
      (Polynomial.monic_X_sub_C θ₃)
  have hq₃_ne : q₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact bridgeCubicPoly_ne_zero m ℝ hfac
  have hlin_deg :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).natDegree = 3 := by
    rw [((Polynomial.monic_X_sub_C θ₁).mul (Polynomial.monic_X_sub_C θ₂)).natDegree_mul'
        (Polynomial.X_sub_C_ne_zero θ₃),
      (Polynomial.monic_X_sub_C θ₁).natDegree_mul' (Polynomial.X_sub_C_ne_zero θ₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hq₃_deg : q₃.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hfac
    rw [bridgeCubicPoly_natDegree, hlin_monic.natDegree_mul' hq₃_ne, hlin_deg] at hdeg
    omega
  have hq₃_lc : q₃.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hfac
    rw [(bridgeCubicPoly_monic m ℝ).leadingCoeff, Polynomial.leadingCoeff_mul,
      hlin_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq₃_one : q₃ = 1 := by
    rw [Polynomial.leadingCoeff, hq₃_deg] at hq₃_lc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq₃_deg, hq₃_lc, map_one]
  rw [hq₃_one, mul_one] at hfac
  exact ⟨θ₁, θ₂, θ₃, hθ₁_lo, hθ₁_hi, hθ₂_hi, hθ₂_lo, hθ₃_hi, hθ₃_lo, hfac⟩

/-- For `2 < m`, `bridgeCubicPoly m ℝ` splits into three distinct linear factors with roots
`θ₁ ∈ (m - 2, m]`, `θ₂ ∈ (-1, 0)`, and `θ₃ < -1`. -/
theorem exists_roots_bridgeCubicPoly {m : ℕ} (hm : 2 < m) :
    ∃ θ₁ θ₂ θ₃ : ℝ, (m : ℝ) - 2 < θ₁ ∧ θ₁ ≤ m ∧ 0 > θ₂ ∧ θ₂ > -1 ∧ -1 > θ₃ ∧
      bridgeCubicPoly m ℝ =
        (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
          (Polynomial.X - Polynomial.C θ₃) := by
  obtain ⟨θ₁, θ₂, θ₃, h1lo, h1hi, h2hi, h2lo, h3hi, -, hfac⟩ :=
    exists_strict_roots_bridgeCubicPoly hm
  exact ⟨θ₁, θ₂, θ₃, by linarith, h1hi.le, h2hi, h2lo, h3hi, hfac⟩

/-- **Full ordered adjacency spectrum of `B_{m, m - 1}` (`m > 2`)**: the three cubic roots satisfy
`θ₁ > m - 2 > 0 > θ₂ > -1 > θ₃`, the spectrum multiset is `{θ₁, m - 2, θ₂, θ₃}` together with
`2 * m - 5` copies of `-1`, the five distinct eigenvalues have multiplicities
`1, 1, 1, 2 * m - 5, 1`, and the sorted eigenvalues `G.adjEigenvalues` take these exact values in
decreasing order. -/
theorem spectrum_completeBridgeGraph_pred {m : ℕ} (hm : 2 < m) :
    let G := completeBridgeGraph m (m - 1) (by omega) (by omega)
    ∃ θ₁ θ₂ θ₃ : ℝ,
      θ₁ > (m : ℝ) - 2 ∧ (m : ℝ) - 2 > 0 ∧ 0 > θ₂ ∧ θ₂ > -1 ∧ -1 > θ₃ ∧
      bridgeCubicPoly m ℝ =
        (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
          (Polynomial.X - Polynomial.C θ₃) ∧
      G.spectrumMultiset =
        {θ₁, (m : ℝ) - 2, θ₂, θ₃} + Multiset.replicate (2 * m - 5) (-1) ∧
      G.eigenvalueMultiplicity θ₁ = 1 ∧
      G.eigenvalueMultiplicity ((m : ℝ) - 2) = 1 ∧
      G.eigenvalueMultiplicity θ₂ = 1 ∧
      G.eigenvalueMultiplicity (-1) = 2 * m - 5 ∧
      G.eigenvalueMultiplicity θ₃ = 1 ∧
      G.adjEigenvalues ⟨0, by simp; omega⟩ = θ₁ ∧
      G.adjEigenvalues ⟨1, by simp; omega⟩ = (m : ℝ) - 2 ∧
      G.adjEigenvalues ⟨2, by simp; omega⟩ = θ₂ ∧
      (∀ i : Fin (Fintype.card (Fin m ⊕ Fin (m - 1))),
        3 ≤ i.1 → i.1 < 2 * m - 2 → G.adjEigenvalues i = -1) ∧
      G.adjEigenvalues ⟨2 * m - 2, by simp; omega⟩ = θ₃ := by
  intro G
  obtain ⟨θ₁, θ₂, θ₃, h1lo, h1hi, h2hi, h2lo, h3hi, h3lo, hfac⟩ :=
    exists_strict_roots_bridgeCubicPoly hm
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1gt : θ₁ > (m : ℝ) - 2 := by linarith
  have hm2gt : (m : ℝ) - 2 > 0 := by linarith
  have hchar : (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃) * (Polynomial.X - Polynomial.C ((m : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (2 * m - 5) := by
    rw [charpoly_adjMatrix_completeBridgeGraph_pred hm ℝ, hfac]
    simp only [map_sub, map_natCast, map_ofNat, map_neg, map_one, sub_neg_eq_add]
  have hspec : G.spectrumMultiset =
      {θ₁, (m : ℝ) - 2, θ₂, θ₃} + Multiset.replicate (2 * m - 5) (-1) := by
    have hne1 : Polynomial.X - Polynomial.C θ₁ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : Polynomial.X - Polynomial.C θ₂ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne3 : Polynomial.X - Polynomial.C θ₃ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne4 : Polynomial.X - Polynomial.C ((m : ℝ) - 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne5 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (2 * m - 5) ≠ 0 :=
      (Polynomial.monic_X_sub_C (-1 : ℝ) |>.pow (2 * m - 5)).ne_zero
    rw [spectrumMultiset_def, hchar,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)
        hne4) hne5),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
      Polynomial.roots_mul (mul_ne_zero hne1 hne2),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hcardN : Fintype.card (Fin m ⊕ Fin (m - 1)) = 2 * m - 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let f : Fin (Fintype.card (Fin m ⊕ Fin (m - 1))) → ℝ := fun i ↦
    if i.1 = 0 then θ₁
    else if i.1 = 1 then (m : ℝ) - 2
    else if i.1 = 2 then θ₂
    else if i.1 < 2 * m - 2 then -1
    else θ₃
  have hf_anti : Antitone f := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    dsimp only [f]
    split_ifs <;> first | omega | linarith
  have hlist_eq :
      List.ofFn f =
        [θ₁, (m : ℝ) - 2, θ₂] ++ List.replicate (2 * m - 5) (-1) ++ [θ₃] := by
    refine List.ext_getElem (by simp [hcardN]; omega) fun k hk1 hk2 ↦ ?_
    rw [List.length_ofFn, hcardN] at hk1
    rw [List.getElem_ofFn]
    dsimp only [f]
    rcases Nat.lt_trichotomy k 2 with hk_lt2 | rfl | hk_gt2
    · interval_cases k
      · simp
      · simp
    · simp
    · by_cases hk_mid : k < 2 * m - 2
      · have hidx1 : k < ([θ₁, (m : ℝ) - 2, θ₂] ++ List.replicate (2 * m - 5) (-1)).length := by
          simp; omega
        have hidx2 : ([θ₁, (m : ℝ) - 2, θ₂] : List ℝ).length ≤ k := by simp; omega
        simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, hk_mid,
          ↓reduceIte]
        rw [List.getElem_append_left hidx1, List.getElem_append_right hidx2,
          List.getElem_replicate]
      · have hidx : ([θ₁, (m : ℝ) - 2, θ₂] ++ List.replicate (2 * m - 5) (-1)).length ≤ k := by
          simp; omega
        simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, hk_mid,
          ↓reduceIte]
        rw [List.getElem_append_right hidx]
        simp
  have hroots_eq : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val := by
    rw [← spectrumMultiset_def, hspec, Fin.univ_val_map, hlist_eq]
    change ({θ₁, (m : ℝ) - 2, θ₂, θ₃} + Multiset.replicate (2 * m - 5) (-1) : Multiset ℝ) =
      ({θ₁, (m : ℝ) - 2, θ₂} + Multiset.replicate (2 * m - 5) (-1) + {θ₃} : Multiset ℝ)
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have heig : G.adjEigenvalues = f := by
    have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots_eq, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
      List.mergeSort_of_pairwise (by
        simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
        exact hf_anti.sortedGE_ofFn)] at hsort
    rw [G.adjEigenvalues_def]
    exact List.ofFn_inj.mp hsort.symm
  have hm_θ₁ : G.eigenvalueMultiplicity θ₁ = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp [show (-1 : ℝ) ≠ θ₁ by linarith, show θ₁ ≠ (m : ℝ) - 2 by linarith,
      show θ₁ ≠ θ₂ by linarith, show θ₁ ≠ θ₃ by linarith]
  have hm_m2 : G.eigenvalueMultiplicity ((m : ℝ) - 2) = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp [show (-1 : ℝ) ≠ (m : ℝ) - 2 by linarith, show (m : ℝ) - 2 ≠ θ₁ by linarith,
      show (m : ℝ) - 2 ≠ θ₂ by linarith, show (m : ℝ) - 2 ≠ θ₃ by linarith]
  have hm_θ₂ : G.eigenvalueMultiplicity θ₂ = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp [show (-1 : ℝ) ≠ θ₂ by linarith, show θ₂ ≠ θ₁ by linarith,
      show θ₂ ≠ (m : ℝ) - 2 by linarith, show θ₂ ≠ θ₃ by linarith]
  have hm_neg1 : G.eigenvalueMultiplicity (-1) = 2 * m - 5 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp [show (-1 : ℝ) ≠ θ₁ by linarith, show (-1 : ℝ) ≠ (m : ℝ) - 2 by linarith,
      show (-1 : ℝ) ≠ θ₂ by linarith, show (-1 : ℝ) ≠ θ₃ by linarith]
  have hm_θ₃ : G.eigenvalueMultiplicity θ₃ = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate]
    simp [show (-1 : ℝ) ≠ θ₃ by linarith, show θ₃ ≠ θ₁ by linarith,
      show θ₃ ≠ (m : ℝ) - 2 by linarith, show θ₃ ≠ θ₂ by linarith]
  refine ⟨θ₁, θ₂, θ₃, h1gt, hm2gt, h2hi, h2lo, h3hi, hfac, hspec,
    hm_θ₁, hm_m2, hm_θ₂, hm_neg1, hm_θ₃, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heig]; simp [f]
  · rw [heig]; simp [f]
  · rw [heig]; simp [f]
  · intro i hi1 hi2
    rw [heig]
    simp [f, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega, hi2]
  · rw [heig]
    simp [f, show 2 * m - 2 ≠ 0 by omega, show 2 * m - 2 ≠ 1 by omega,
      show 2 * m - 2 ≠ 2 by omega]

/-- Whenever `2 < m`, the second largest adjacency eigenvalue `λ₂` of
`completeBridgeGraph m (m - 1)` equals `m - 2`. -/
theorem adjEigenvalues_one_completeBridgeGraph_pred {m : ℕ} (hm : 2 < m) :
    (completeBridgeGraph m (m - 1) (by omega) (by omega)).adjEigenvalues
      ⟨1, by simp; omega⟩ = (m : ℝ) - 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ :=
    spectrum_completeBridgeGraph_pred hm
  exact h1

/-- Whenever `2 < m`, the third and fourth non-`-1` eigenvalues `λ^*_3` (`adjEigenvalues 2`) and
`λ^*_4` (`adjEigenvalues (2 * m - 2)`) of `completeBridgeGraph m (m - 1)` satisfy
`-3 ≤ λ^*_3 + λ^*_4 ≤ -2` and `2 / m ≤ λ^*_3 * λ^*_4 ≤ 2 / (m - 1)`. -/
theorem bounds_lambda_three_four_completeBridgeGraph_pred {m : ℕ} (hm : 2 < m) :
    let G := completeBridgeGraph m (m - 1) (by omega) (by omega)
    let lam₃ := G.adjEigenvalues ⟨2, by simp; omega⟩
    let lam₄ := G.adjEigenvalues ⟨2 * m - 2, by simp; omega⟩;
    -3 ≤ lam₃ + lam₄ ∧ lam₃ + lam₄ ≤ -2 ∧
      2 / (m : ℝ) ≤ lam₃ * lam₄ ∧ lam₃ * lam₄ ≤ 2 / ((m : ℝ) - 1) := by
  intro G lam₃ lam₄
  obtain ⟨θ₁, θ₂, θ₃, _, _, _, _, _, hfac, _, _, _, _, _, _, h0, _, h2, _, hlast⟩ :=
    spectrum_completeBridgeGraph_pred hm
  have hlam₁_bounds :=
    adjEigenvalues_zero_completeBridgeGraph_bounds (m := m) (n := m - 1)
      (by omega) (by omega) (by omega)
  have hθ₁_bounds : (m : ℝ) - 1 ≤ θ₁ ∧ θ₁ ≤ m := by
    simpa [G, h0] using hlam₁_bounds
  have hcoeff2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hfac
  have hcoeff0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hfac
  have hcub2 : (bridgeCubicPoly m ℝ).coeff 2 = 3 - (m : ℝ) := by
    rw [bridgeCubicPoly_eq_add_C]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hcub0 : (bridgeCubicPoly m ℝ).coeff 0 = -2 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, bridgeCubicPoly_eval]
    ring
  have hlin2 :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).coeff 2 = -(θ₁ + θ₂ + θ₃) := by
    have hexp :
        (Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
          (Polynomial.X - Polynomial.C θ₃) =
          Polynomial.X ^ 3 + Polynomial.C (-(θ₁ + θ₂ + θ₃)) * Polynomial.X ^ 2 +
            Polynomial.C (θ₁ * θ₂ + θ₁ * θ₃ + θ₂ * θ₃) * Polynomial.X -
            Polynomial.C (θ₁ * θ₂ * θ₃) := by
      simp only [map_neg, map_add, map_mul]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hlin0 :
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂) *
        (Polynomial.X - Polynomial.C θ₃)).coeff 0 = -(θ₁ * θ₂ * θ₃) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
  rw [hcub2, hlin2] at hcoeff2
  rw [hcub0, hlin0] at hcoeff0
  have hsum : θ₂ + θ₃ = (m : ℝ) - 3 - θ₁ := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le hm1_pos hθ₁_bounds.1
  have hprod : θ₂ * θ₃ = 2 / θ₁ := by
    refine eq_div_of_mul_eq hθ₁_pos.ne' ?_
    linarith
  change -3 ≤ lam₃ + lam₄ ∧ lam₃ + lam₄ ≤ -2 ∧
    2 / (m : ℝ) ≤ lam₃ * lam₄ ∧ lam₃ * lam₄ ≤ 2 / ((m : ℝ) - 1)
  rw [show lam₃ = θ₂ from h2, show lam₄ = θ₃ from hlast, hsum, hprod]
  refine ⟨by linarith [hθ₁_bounds.2], by linarith [hθ₁_bounds.1], ?_, ?_⟩
  · exact div_le_div_of_nonneg_left (by norm_num) hθ₁_pos hθ₁_bounds.2
  · exact div_le_div_of_nonneg_left (by norm_num) hm1_pos hθ₁_bounds.1

end BridgePredSpectrum

/-! ### 5. Concrete Small-Bridge Witnesses -/

section ConcreteWitnesses

/-- Concrete characteristic polynomial of `B_{3,2}` over any commutative ring `R`:
`(X ^ 3 - 4 * X - 2) * (X - 1) * (X + 1)`. -/
theorem charpoly_adjMatrix_completeBridgeGraph_three_two (R : Type*) [CommRing R] :
    ((completeBridgeGraph 3 2 (by decide) (by decide)).adjMatrix R).charpoly =
      (Polynomial.X ^ 3 - 4 * Polynomial.X - 2) * (Polynomial.X - 1) * (Polynomial.X + 1) := by
  rw [charpoly_adjMatrix_completeBridgeGraph_pred (m := 3) (by decide) R, bridgeCubicPoly_def]
  norm_num
  ring

/-- In `B_{3,2}`, `-1` is a simple adjacency eigenvalue (multiplicity `1`). -/
theorem eigenvalueMultiplicity_completeBridgeGraph_three_two_neg_one :
    (completeBridgeGraph 3 2 (by decide) (by decide)).eigenvalueMultiplicity (-1) = 1 :=
  eigenvalueMultiplicity_completeBridgeGraph_neg_one (m := 3) (n := 2) (by decide) (by decide)

/-- In `B_{3,2}`, the second largest adjacency eigenvalue `λ₂` equals `1`. -/
theorem adjEigenvalues_one_completeBridgeGraph_three_two :
    (completeBridgeGraph 3 2 (by decide) (by decide)).adjEigenvalues ⟨1, by decide⟩ = 1 := by
  have h := adjEigenvalues_one_completeBridgeGraph_pred (m := 3) (by decide)
  norm_num at h
  exact h

/-- Concrete characteristic polynomial of `B_{4,3}` over any commutative ring `R`:
`(X ^ 3 - X ^ 2 - 6 * X - 2) * (X - 2) * (X + 1) ^ 3`. -/
theorem charpoly_adjMatrix_completeBridgeGraph_four_three (R : Type*) [CommRing R] :
    ((completeBridgeGraph 4 3 (by decide) (by decide)).adjMatrix R).charpoly =
      (Polynomial.X ^ 3 - Polynomial.X ^ 2 - 6 * Polynomial.X - 2) *
        (Polynomial.X - 2) * (Polynomial.X + 1) ^ 3 := by
  rw [charpoly_adjMatrix_completeBridgeGraph_pred (m := 4) (by decide) R, bridgeCubicPoly_def]
  norm_num
  ring

end ConcreteWitnesses

end Papers.arxiv_2011_08938
