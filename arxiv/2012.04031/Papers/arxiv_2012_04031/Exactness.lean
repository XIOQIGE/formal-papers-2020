module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04031.HyperbolicCone

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Real Schur–Horn Theorem and Exactness of $H(e_k^n)$ for $k \in \{1, n - 1, n\}$

Formalizes the real symmetric Schur–Horn theorem (Section 4.2, `thm:Schur-Horn`), the strict
positivity lemma for vectors in $H(e_{n-1}^n)$ with a negative coordinate (Section 6), the
exactness of the hyperbolic relaxation $H(e_k^n)$ for the set of eigenvalue vectors of matrices in
$\mathcal{S}^{n,k}$ when $k \in \{1, n - 1, n\}$ (Sections 2.2 and 6, `thm:k=n-1`), and the
resulting convexity of the set of eigenvalue vectors of matrices in $\mathcal{S}^{n, n-1}$
(Section 2.2 Corollary), under standard Lean axioms.

## Main declarations

- `schurHorn_forward`, `schurHorn_converse`, `schurHorn_iff`: real symmetric Schur–Horn theorem
  (`thm:Schur-Horn`).
- `exists_isHermitian_diag_zero_of_sum_eq_zero`: every zero-sum real vector is the eigenvalue
  vector of a real symmetric matrix with zero diagonal.
- `pos_of_ne_of_neg_mem_hyperbolicConeEsymm`: if $x \in H(e_{n-1}^n)$ has a negative entry, all
  other entries of $x$ are strictly positive.
- `thm_exactness_self`, `thm_exactness_one`, `thm_exactness_n_sub_one`, `thm_k_n_1`: exactness of
  $H(e_k^n)$ for $k \in \{1, n - 1, n\}$ (`thm:k=n-1`).
- `eigenvalueVec_s_n_sub_one_eq_hyperbolicConeEsymm`, `cor_eigenvalueVec_s_n_sub_one_convex`:
  identification with $H(e_{n-1}^n)$ and convexity of the set of eigenvalue vectors of
  $\mathcal{S}^{n, n-1}$.

## Source correspondence

- Section 4.2 (`thm:Schur-Horn`): `schurHorn_forward`, `schurHorn_converse`, `schurHorn_iff`.
- Section 6 (Lemma on $H(e_{n-1}^n)$): `pos_of_ne_of_neg_mem_hyperbolicConeEsymm`.
- Section 2.2 & Section 6 (`thm:k=n-1`): `thm_exactness_self`, `thm_exactness_one`,
  `thm_exactness_n_sub_one`, `thm_k_n_1`.
- Section 2.2 (Corollary): `cor_eigenvalueVec_s_n_sub_one_convex`.

## Formalization Notes

None for these results.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Polynomial Finset Set Topology

/-! ### 1. Real Symmetric Schur–Horn Theorem (`thm:Schur-Horn`) -/

private theorem sum_Iic_comp_perm_le_of_antitone {n : ℕ} {lam : Fin n → ℝ} (hlam : Antitone lam)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i ∈ Finset.Iic j, lam (σ i) ≤ ∑ i ∈ Finset.Iic j, lam i := by
  let A : Finset (Fin n) := Finset.Iic j
  let B : Finset (Fin n) := A.map σ.toEmbedding
  have hsumB : ∑ i ∈ A, lam (σ i) = ∑ k ∈ B, lam k := by
    rw [Finset.sum_map]
    rfl
  have hcard : (B \ A).card = (A \ B).card := by
    have hAB : B.card = A.card := Finset.card_map σ.toEmbedding
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B
    rw [Finset.inter_comm] at h2
    omega
  have hle_B : ∑ k ∈ B \ A, lam k ≤ ((B \ A).card : ℝ) * lam j := by
    calc ∑ k ∈ B \ A, lam k
        ≤ ∑ _ ∈ B \ A, lam j := Finset.sum_le_sum fun k hk ↦ by
          have hkA : k ∉ A := (Finset.mem_sdiff.mp hk).2
          have hjk : j ≤ k := le_of_lt (not_le.mp (by simpa [A] using hkA))
          exact hlam hjk
      _ = ((B \ A).card : ℝ) * lam j := by simp
  have hge_A : ((A \ B).card : ℝ) * lam j ≤ ∑ i ∈ A \ B, lam i := by
    calc ((A \ B).card : ℝ) * lam j
        = ∑ _ ∈ A \ B, lam j := by simp
      _ ≤ ∑ i ∈ A \ B, lam i := Finset.sum_le_sum fun i hi ↦ by
          have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
          exact hlam (Finset.mem_Iic.mp hiA)
  have hdiff : ∑ k ∈ B \ A, lam k ≤ ∑ i ∈ A \ B, lam i := by
    calc ∑ k ∈ B \ A, lam k
        ≤ ((B \ A).card : ℝ) * lam j := hle_B
      _ = ((A \ B).card : ℝ) * lam j := by rw [hcard]
      _ ≤ ∑ i ∈ A \ B, lam i := hge_A
  have hsplitB : ∑ k ∈ B \ A, lam k + ∑ k ∈ B ∩ A, lam k = ∑ k ∈ B, lam k := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  have hsplitA : ∑ i ∈ A \ B, lam i + ∑ i ∈ A ∩ B, lam i = ∑ i ∈ A, lam i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  rw [Finset.inter_comm A B] at hsplitA
  change ∑ i ∈ A, lam (σ i) ≤ ∑ i ∈ A, lam i
  linarith

private theorem prefixSum_le_of_sum_Iic_le {n : ℕ} {d lam : Fin n → ℝ}
    (hpref : ∀ j : Fin n, ∑ i ∈ Finset.Iic j, d i ≤ ∑ i ∈ Finset.Iic j, lam i)
    (hsum : ∑ i : Fin n, d i = ∑ i : Fin n, lam i) (k : ℕ) :
    TauCeti.prefixSum k d ≤ TauCeti.prefixSum k lam := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [TauCeti.prefixSum_zero]
  · by_cases hkn : k ≤ n
    · let j : Fin n := ⟨k - 1, by omega⟩
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k) = Finset.Iic j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def, j]
        omega
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, hfilt]
      exact hpref j
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega), hsum]

private theorem isHermitian_unitary_conj_diagonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) : (U * Matrix.diagonal w * star U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, star_trivial, Matrix.mul_assoc]

private theorem isEigenvalueVec_unitary_conj_diagonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℝ) (w : Fin n → ℝ) :
    IsEigenvalueVec (U * Matrix.diagonal w * star U) w := by
  rw [isEigenvalueVec_iff_charpoly]
  refine ⟨isHermitian_unitary_conj_diagonal U w, ?_⟩
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU,
    Matrix.one_mul, Matrix.charpoly_diagonal]

/-- **Real Schur–Horn theorem, forward direction**: for any real symmetric matrix with diagonal
entries `d` and nonincreasing eigenvalue vector `lam`, the prefix sums of `d` are bounded above
by the prefix sums of `lam` and their total sums coincide. -/
theorem schurHorn_forward {n : ℕ} {d lam : Fin n → ℝ} (hlam : Antitone lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = d i)
    (heig : IsEigenvalueVec M lam) :
    (∀ j : Fin n, ∑ i ∈ Finset.Iic j, d i ≤ ∑ i ∈ Finset.Iic j, lam i) ∧
      ∑ i : Fin n, d i = ∑ i : Fin n, lam i := by
  have hd_mem_ev :
      d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hM.eigenvalues ∘ σ) := by
    rw [← hM.range_re_diag_unitary_mul_mul_star]
    refine ⟨(1 : unitaryGroup (Fin n) ℝ), ?_⟩
    ext k
    simp [hdiag k]
  rcases (isEigenvalueVec_def M lam).mp heig with ⟨_, τ, hτ⟩
  have hrange : (Set.range fun σ : Equiv.Perm (Fin n) ↦ hM.eigenvalues ∘ σ) =
      Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ := by
    ext v
    simp only [Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨τ⁻¹ * σ, by rw [hτ]; ext i; simp⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨τ * σ, by rw [hτ]; rfl⟩
  have hd_mem : d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ) := by
    rwa [← hrange]
  refine ⟨fun j ↦ ?_, ?_⟩
  · let S : Set (Fin n → ℝ) :=
      {x | ∑ i ∈ Finset.Iic j, x i ≤ ∑ i ∈ Finset.Iic j, lam i}
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      change ∑ i ∈ Finset.Iic j, (a * x i + b * y i) ≤ ∑ i ∈ Finset.Iic j, lam i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc a * (∑ i ∈ Finset.Iic j, x i) + b * (∑ i ∈ Finset.Iic j, y i)
          ≤ a * (∑ i ∈ Finset.Iic j, lam i) + b * (∑ i ∈ Finset.Iic j, lam i) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * ∑ i ∈ Finset.Iic j, lam i := by ring
        _ = ∑ i ∈ Finset.Iic j, lam i := by rw [hab, one_mul]
    have hsub : (Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ) ⊆ S := by
      rintro _ ⟨σ, rfl⟩
      exact sum_Iic_comp_perm_le_of_antitone hlam σ j
    exact convexHull_min hsub hS_conv hd_mem
  · let T : Set (Fin n → ℝ) := {x | ∑ i : Fin n, x i = ∑ i : Fin n, lam i}
    have hT_conv : Convex ℝ T := by
      intro x hx y hy a b _ _ hab
      change ∑ i : Fin n, (a * x i + b * y i) = ∑ i : Fin n, lam i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
      calc a * (∑ i : Fin n, lam i) + b * (∑ i : Fin n, lam i)
          = (a + b) * ∑ i : Fin n, lam i := by ring
        _ = ∑ i : Fin n, lam i := by rw [hab, one_mul]
    have hsub : (Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ) ⊆ T := by
      rintro _ ⟨σ, rfl⟩
      exact Equiv.sum_comp σ lam
    exact convexHull_min hsub hT_conv hd_mem

/-- **Real Schur–Horn theorem, converse direction**: given a nonincreasing vector `d` majorized
by `lam` (with matching prefix-sum inequalities and equal total sum), there exists a real
symmetric matrix with diagonal `d` and eigenvalue vector `lam`. -/
theorem schurHorn_converse {n : ℕ} {d lam : Fin n → ℝ} (hd : Antitone d)
    (hpref : ∀ j : Fin n, ∑ i ∈ Finset.Iic j, d i ≤ ∑ i ∈ Finset.Iic j, lam i)
    (hsum : ∑ i : Fin n, d i = ∑ i : Fin n, lam i) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      M.IsHermitian ∧ (∀ i, M i i = d i) ∧ IsEigenvalueVec M lam := by
  let K : Set (Fin n → ℝ) := convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hperm : ∀ (τ : Equiv.Perm (Fin n)) {x : Fin n → ℝ}, x ∈ K → x ∘ τ ∈ K := by
    intro τ x hx
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun v ↦ v ∘ τ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsub : (Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ) ⊆ L ⁻¹' K := by
      rintro _ ⟨σ, rfl⟩
      exact subset_convexHull ℝ _ ⟨σ * τ, rfl⟩
    exact convexHull_min hsub (hK_conv.linear_preimage L) hx
  have hK_rh : ∀ x ∈ K, ∀ (i j : Fin n) (δ : ℝ),
      0 ≤ δ → δ ≤ x i - x j → TauCeti.robinHood x i j δ ∈ K :=
    fun x hx i j δ hδ hδ' ↦ hK_conv.robinHood_mem hx (hperm (Equiv.swap i j) hx) hδ hδ'
  have hlam_mem : lam ∈ K := subset_convexHull ℝ _ ⟨1, rfl⟩
  have hd_mem : d ∈ K :=
    TauCeti.mem_of_prefixSum_le_of_sum_eq hK_rh hlam_mem hd
      (prefixSum_le_of_sum_Iic_le hpref hsum) hsum
  obtain ⟨U, hU, hU_diag⟩ :=
    Matrix.exists_mem_unitaryGroup_re_diag_mul_diagonal_mul_star_eq (𝕜 := ℝ) hd_mem
  refine ⟨U * Matrix.diagonal lam * star U, isHermitian_unitary_conj_diagonal U lam,
    fun i ↦ by simpa using hU_diag i, isEigenvalueVec_unitary_conj_diagonal hU lam⟩

/-- **Real symmetric Schur–Horn theorem (`thm:Schur-Horn`)**: for nonincreasing real vectors `d`
and `lam`, there exists a real symmetric matrix with diagonal `d` and eigenvalue vector `lam` if
and only if `d` is majorized by `lam`. -/
theorem schurHorn_iff {n : ℕ} {d lam : Fin n → ℝ} (hd : Antitone d) (hlam : Antitone lam) :
    (∃ M : Matrix (Fin n) (Fin n) ℝ,
        M.IsHermitian ∧ (∀ i, M i i = d i) ∧ IsEigenvalueVec M lam) ↔
      (∀ j : Fin n, ∑ i ∈ Finset.Iic j, d i ≤ ∑ i ∈ Finset.Iic j, lam i) ∧
        ∑ i : Fin n, d i = ∑ i : Fin n, lam i :=
  ⟨fun ⟨_, hM, hdiag, heig⟩ ↦ schurHorn_forward hlam hM hdiag heig,
   fun ⟨hpref, hsum⟩ ↦ schurHorn_converse hd hpref hsum⟩

/-- Every real vector with zero sum is an eigenvalue vector of a real symmetric matrix with
identically zero diagonal entries (consequence of `schurHorn_converse`). -/
theorem exists_isHermitian_diag_zero_of_sum_eq_zero {n : ℕ} {w : Fin n → ℝ}
    (hw : ∑ i : Fin n, w i = 0) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      L.IsHermitian ∧ (∀ i, L i i = 0) ∧ IsEigenvalueVec L w := by
  let revEquiv : Equiv.Perm (Fin n) :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let τ : Equiv.Perm (Fin n) := revEquiv.trans (Tuple.sort w)
  let lam : Fin n → ℝ := w ∘ τ
  have hlam : Antitone lam := fun a b hab ↦
    Tuple.monotone_sort w (Fin.rev_le_rev.mpr hab)
  have hsum_lam : ∑ i : Fin n, lam i = 0 := (Equiv.sum_comp τ w).trans hw
  have hpref : ∀ j : Fin n, ∑ i ∈ Finset.Iic j, (0 : Fin n → ℝ) i ≤
      ∑ i ∈ Finset.Iic j, lam i := by
    intro j
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    by_cases hj : 0 ≤ lam j
    · exact Finset.sum_nonneg fun i hi ↦ hj.trans (hlam (Finset.mem_Iic.mp hi))
    · have hcompl_le : ∑ i ∈ (Finset.Iic j)ᶜ, lam i ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ by
          have hji : j ≤ i := le_of_lt (not_le.mp (by simpa using hi))
          exact (hlam hji).trans (le_of_not_ge hj)
      have hsplit := Finset.sum_add_sum_compl (Finset.Iic j) lam
      linarith
  obtain ⟨L, hL, hL_diag, hL_eig⟩ :=
    schurHorn_converse (d := 0) (lam := lam) (fun _ _ _ ↦ le_rfl) hpref (by simp [hsum_lam])
  refine ⟨L, hL, hL_diag, ?_⟩
  have hcomp : lam ∘ τ.symm = w := by
    ext i
    simp [lam]
  simpa [hcomp] using hL_eig.comp_perm τ.symm

/-! ### 2. Strict Positivity Lemma for $H(e_{n-1}^n)$ -/

/-- **Strict positivity in $H(e_{n-1}^n)$**: if $x \in H(e_{n-1}^n)$ has a negative entry
$x_{i_0} < 0$, then every other entry $x_j$ ($j \ne i_0$) is strictly positive. -/
theorem pos_of_ne_of_neg_mem_hyperbolicConeEsymm {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ hyperbolicConeEsymm n (n - 1)) {i₀ : Fin n} (hi₀ : x i₀ < 0)
    {j : Fin n} (hj : j ≠ i₀) : 0 < x j := by
  have hne : i₀.1 ≠ j.1 := fun h ↦ hj (Fin.ext h).symm
  have hn2 : 2 ≤ n := by omega
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hj_neg | hj_zero
  · have hbound := card_neg_le_of_mem_hyperbolicConeEsymm (Nat.sub_le n 1) hx
    have hsub : ({i₀, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun m ↦ x m < 0 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hm with rfl | rfl
      · exact hi₀
      · exact hj_neg
    have hcard2 : ({i₀, j} : Finset (Fin n)).card = 2 := Finset.card_pair hj.symm
    have h2le : 2 ≤ #{m : Fin n | x m < 0} := hcard2 ▸ Finset.card_le_card hsub
    omega
  · have hbound :=
      card_neg_le_of_mem_hyperbolicConeEsymm_of_zero (by omega : n - 1 < n) hx hj_zero
    have hpos : 0 < #{m : Fin n | x m < 0} :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    omega

/-! ### 3. Exactness of $H(e_k^n)$ for $k \in \{1, n - 1, n\}$ (`thm:k=n-1`) & Convexity -/

private theorem eval_esymm_one {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ 1) = ∑ i : Fin n, x i := by
  rw [eval_esymm_eq_sum, Finset.powersetCard_one, Finset.sum_map]
  simp

private theorem eval_esymm_n_sub_one_eq_prod_mul_sum_inv {n : ℕ} (hn : 1 ≤ n)
    {y : Fin n → ℝ} (hy : ∀ i, y i ≠ 0) :
    MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℝ (n - 1)) =
      (∏ i : Fin n, y i) * ∑ i : Fin n, (y i)⁻¹ := by
  rw [eval_esymm_eq_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun i _ ↦ Finset.univ.erase i) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp [Finset.card_erase_of_mem]⟩
  · intro i₁ _ i₂ _ h
    by_contra hne
    have hmem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
    rw [← h] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hc : sᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hs.2]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hji
      by_contra hjs
      have hjc : j ∈ sᶜ := Finset.mem_compl.mpr hjs
      rw [hi, Finset.mem_singleton] at hjc
      exact hji hjc
    · intro hjs hji
      subst hji
      have hic : j ∈ sᶜ := by rw [hi]; exact Finset.mem_singleton_self j
      exact (Finset.mem_compl.mp hic) hjs
  · intro i _
    rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ i)]
    field_simp [hy i]

private theorem exists_shift_frontier_hyperbolicConeEsymm {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ hyperbolicConeEsymm n (n - 1)) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      (fun i ↦ x i - t₀) ∈ hyperbolicConeEsymm n (n - 1) ∧
      MvPolynomial.eval (fun i ↦ x i - t₀) (MvPolynomial.esymm (Fin n) ℝ (n - 1)) = 0 := by
  let f : ℝ → Fin n → ℝ := fun t i ↦ x i - t
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ f t ∈ hyperbolicConeEsymm n (n - 1)}
  have hcont : Continuous f := continuous_pi fun i ↦ continuous_const.sub continuous_id
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa [f] using hx⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(∑ i : Fin n, x i) / (n : ℝ), fun t ht ↦ ?_⟩
    have h1 := (mem_hyperbolicConeEsymm_iff.mp ht.2) 1 (by omega : 1 ≤ n - 1)
    rw [eval_esymm_one] at h1
    have hsum : ∑ i : Fin n, (x i - t) = (∑ i : Fin n, x i) - (n : ℝ) * t := by
      simp [Finset.sum_sub_distrib]
    rw [hsum] at h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hn_pos]
    linarith
  have hS_cl : IsClosed S := by
    have hSeq : S = Set.Ici (0 : ℝ) ∩ f ⁻¹' hyperbolicConeEsymm n (n - 1) := by
      ext t
      rfl
    rw [hSeq]
    exact isClosed_Ici.inter ((isClosed_hyperbolicConeEsymm n (n - 1)).preimage hcont)
  let t₀ : ℝ := sSup S
  have ht₀ : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have hfr : f t₀ ∈ frontier (hyperbolicConeEsymm n (n - 1)) := by
    by_contra hnotfr
    have hint : f t₀ ∈ interior (hyperbolicConeEsymm n (n - 1)) := by
      by_contra hni
      exact hnotfr ⟨subset_closure ht₀.2, hni⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont.continuousAt (x := t₀)).eventually (mem_interior_iff_mem_nhds.mp hint))
    have hdist : dist (t₀ + δ / 2) t₀ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    have ht'_mem : t₀ + δ / 2 ∈ S := ⟨by linarith [ht₀.1], hball hdist⟩
    linarith [le_csSup hS_bdd ht'_mem]
  exact ⟨t₀, ht₀.1, ht₀.2,
    (mem_frontier_hyperbolicConeEsymm_iff (by omega : 1 ≤ n - 1) (Nat.sub_le n 1) ht₀.2).mp hfr⟩

private theorem exists_inv_of_isEigenvalueVec_inv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hL : L.IsHermitian) (hL_eig : IsEigenvalueVec L (fun i ↦ (y i)⁻¹))
    (hy : ∀ i, y i ≠ 0) :
    ∃ M' : Matrix (Fin n) (Fin n) ℝ,
      M'.IsHermitian ∧ IsUnit M'.det ∧ M'⁻¹ = L ∧ IsEigenvalueVec M' y := by
  rcases (isEigenvalueVec_def L (fun i ↦ (y i)⁻¹)).mp hL_eig with ⟨_, σ, hσ⟩
  let U : Matrix (Fin n) (Fin n) ℝ := hL.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin n) ℝ := hL.eigenvectorUnitary.2
  have hL_spec : L = U * Matrix.diagonal hL.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hL.spectral_theorem
  let w : Fin n → ℝ := fun i ↦ y (σ.symm i)
  have hmul_diag : Matrix.diagonal w * Matrix.diagonal hL.eigenvalues = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hev : hL.eigenvalues i = (y (σ.symm i))⁻¹ := by
        have h := congrFun hσ (σ.symm i)
        simpa using h.symm
      simp [w, hev, mul_inv_cancel₀ (hy (σ.symm i))]
    · simp [hij]
  let M' : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal w * star U
  have hM'_mul_L : M' * L = 1 := by
    calc M' * L
        = (U * Matrix.diagonal w * star U) * (U * Matrix.diagonal hL.eigenvalues * star U) :=
            congrArg (M' * ·) hL_spec
      _ = U * (Matrix.diagonal w * (star U * U) * Matrix.diagonal hL.eigenvalues) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal w * Matrix.diagonal hL.eigenvalues) * star U := by
            rw [Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
      _ = 1 := by
            rw [hmul_diag, Matrix.mul_one, Unitary.mul_star_self_of_mem hU]
  have hM'_det : IsUnit M'.det :=
    isUnit_iff_exists_inv.mpr ⟨L.det, by rw [← Matrix.det_mul, hM'_mul_L, Matrix.det_one]⟩
  have hM'_inv : M'⁻¹ = L := Matrix.inv_eq_right_inv hM'_mul_L
  have hM'_eig_w : IsEigenvalueVec M' w := isEigenvalueVec_unitary_conj_diagonal hU w
  have hM'_eig : IsEigenvalueVec M' y := by
    have hcomp : w ∘ σ = y := by
      ext i
      simp [w]
    simpa [hcomp] using hM'_eig_w.comp_perm σ
  exact ⟨M', isHermitian_unitary_conj_diagonal U w, hM'_det, hM'_inv, hM'_eig⟩

private theorem det_eq_prod_eigenvalues {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) : B.det = ∏ i : Fin m, hB.eigenvalues i := by
  let U : Matrix (Fin m) (Fin m) ℝ := hB.eigenvectorUnitary
  have hB_spec : B = U * Matrix.diagonal hB.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  calc B.det
      = (U * Matrix.diagonal hB.eigenvalues * star U).det := congrArg Matrix.det hB_spec
    _ = (U * star U).det * (Matrix.diagonal hB.eigenvalues).det := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
          ring
    _ = ∏ i : Fin m, hB.eigenvalues i := by
          rw [Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2, Matrix.det_one, one_mul,
            Matrix.det_diagonal]

private theorem isKLocallyPosSemidef_n_sub_one_of_minors_zero {n : ℕ}
    {M' : Matrix (Fin n) (Fin n) ℝ} (hM' : M'.IsHermitian) {y : Fin n → ℝ}
    (hy : IsEigenvalueVec M' y) {i₀ : Fin n} (hpos : ∀ j : Fin n, j ≠ i₀ → 0 < y j)
    (hmin : ∀ s : Finset (Fin n), s.card = n - 1 → M'.principalMinor s = 0) :
    isKLocallyPosSemidef (n - 1) M' := by
  rcases (isEigenvalueVec_def M' y).mp hy with ⟨_, σ, hσ⟩
  have hcard_M' : #{i : Fin n | hM'.eigenvalues i ≤ 0} ≤ 1 := by
    have hbij : #{i : Fin n | hM'.eigenvalues i ≤ 0} = #{j : Fin n | y j ≤ 0} := by
      symm
      refine Finset.card_bij (fun j _ ↦ σ j) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [hσ] using hj
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa [hσ] using hi
    have hsub : Finset.univ.filter (fun j : Fin n ↦ y j ≤ 0) ⊆ {i₀} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact not_lt.mpr (Finset.mem_filter.mp hj).2 (hpos j hne)
    rw [hbij]
    exact (Finset.card_le_card hsub).trans (by simp)
  rw [isKLocallyPosSemidef_def]
  refine ⟨hM', fun s hs ↦ ?_⟩
  let φ : Fin (n - 1) ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let e : Fin (n - 1) ↪ Fin n :=
    ⟨fun i ↦ (φ i).1, fun a b h ↦ φ.injective (Subtype.ext h)⟩
  let B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := M'.submatrix e e
  have hB : B.IsHermitian := hM'.submatrix e
  have hsub_eq : M'.submatrix (Subtype.val : s → Fin n) Subtype.val =
      B.submatrix φ.symm φ.symm := by
    ext a b
    change M' a.1 b.1 = M' (φ (φ.symm a)).1 (φ (φ.symm b)).1
    simp
  have hB_det : B.det = 0 := by
    have hre :
        B = (M'.submatrix (Subtype.val : s → Fin n) Subtype.val).reindex φ.symm φ.symm := by
      ext a b
      simp [B, e, Matrix.reindex_apply]
      rfl
    rw [hre, Matrix.det_reindex_self, ← Matrix.principalMinor_def, hmin s hs]
  have hprod_zero : ∏ i : Fin (n - 1), hB.eigenvalues i = 0 := by
    rw [← det_eq_prod_eigenvalues hB, hB_det]
  obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
  have hcard_B : #{j : Fin (n - 1) | hB.eigenvalues j ≤ 0} ≤ 1 :=
    ((Matrix.Interlaces.submatrix hM' e).card_eigenvalues_le_le 0).trans hcard_M'
  have hB_nonneg : ∀ j : Fin (n - 1), 0 ≤ hB.eigenvalues j := by
    intro j
    by_contra hneg
    push Not at hneg
    have hne : j ≠ j₀ := fun h ↦ by subst h; linarith
    have hsub : ({j, j₀} : Finset (Fin (n - 1))) ⊆
        Finset.univ.filter fun i ↦ hB.eigenvalues i ≤ 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl
      · exact hneg.le
      · exact hj₀.le
    have h2 : 2 ≤ #{i : Fin (n - 1) | hB.eigenvalues i ≤ 0} :=
      (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    omega
  have hB_psd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr hB_nonneg
  rw [hsub_eq]
  exact hB_psd.submatrix φ.symm

/-- **Theorem `thm:k=n-1`, case $k = n$**: every $x \in H(e_n^n)$ is the eigenvalue vector of a
positive semidefinite matrix (`Matrix.diagonal x`). -/
theorem thm_exactness_self {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ hyperbolicConeEsymm n n) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, isKLocallyPosSemidef n M ∧ IsEigenvalueVec M x := by
  have hnonneg : ∀ i : Fin n, 0 ≤ x i := by
    have hcard := card_neg_le_of_mem_hyperbolicConeEsymm le_rfl hx
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    intro i
    exact not_lt.mp (hcard (Finset.mem_univ i))
  refine ⟨Matrix.diagonal x, ?_, isEigenvalueVec_diagonal x⟩
  rw [isKLocallyPosSemidef_self_iff]
  exact Matrix.posSemidef_diagonal_iff.mpr hnonneg

/-- **Theorem `thm:k=n-1`, case $k = 1$**: every $x \in H(e_1^n)$ is the eigenvalue vector of a
symmetric matrix with nonnegative diagonal entries ($\mathcal{S}^{n,1}$). -/
theorem thm_exactness_one {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ hyperbolicConeEsymm n 1) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, isKLocallyPosSemidef 1 M ∧ IsEigenvalueVec M x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Matrix.diagonal x, ?_, isEigenvalueVec_diagonal x⟩
    rw [isKLocallyPosSemidef_one_iff]
    exact ⟨(isEigenvalueVec_iff_charpoly x).mp (isEigenvalueVec_diagonal x) |>.1,
      fun i ↦ Fin.elim0 i⟩
  · have hsum_nn : 0 ≤ ∑ i : Fin n, x i := by
      have h1 := (mem_hyperbolicConeEsymm_iff.mp hx) 1 le_rfl
      rwa [eval_esymm_one] at h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let c : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
    have hc_nn : 0 ≤ c := div_nonneg hsum_nn hn_pos.le
    let w : Fin n → ℝ := fun i ↦ x i - c
    have hw_sum : ∑ i : Fin n, w i = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, c]
      field_simp [hn_pos.ne']
      ring
    obtain ⟨M₀, hM₀, hM₀_diag, hM₀_eig⟩ := exists_isHermitian_diag_zero_of_sum_eq_zero hw_sum
    refine ⟨M₀ + c • 1, ?_, ?_⟩
    · rw [isKLocallyPosSemidef_one_iff]
      refine ⟨hM₀.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)), fun i ↦ ?_⟩
      simp [hM₀_diag i, hc_nn]
    · have hshift : (fun i : Fin n ↦ w i + c) = x := by
        ext i
        simp [w]
      simpa [hshift] using hM₀_eig.add_smul_one c

/-- **Theorem `thm:k=n-1`, case $k = n - 1$**: every $x \in H(e_{n-1}^n)$ is the eigenvalue vector
of a matrix in $\mathcal{S}^{n, n-1}$. -/
theorem thm_exactness_n_sub_one {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ hyperbolicConeEsymm n (n - 1)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, isKLocallyPosSemidef (n - 1) M ∧ IsEigenvalueVec M x := by
  by_cases hn : n ≤ 1
  · have hsub0 : n - 1 = 0 := by omega
    rw [hsub0]
    refine ⟨Matrix.diagonal x, ?_, isEigenvalueVec_diagonal x⟩
    rw [isKLocallyPosSemidef_def]
    have hH : (Matrix.diagonal x).IsHermitian :=
      ((isEigenvalueVec_iff_charpoly x).mp (isEigenvalueVec_diagonal x)).1
    refine ⟨hH, fun s hs ↦ ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH.submatrix Subtype.val, fun v ↦ ?_⟩
    have hemp : s = ∅ := Finset.card_eq_zero.mp hs
    subst hemp
    simp [dotProduct]
  · by_cases hnn : ∀ i : Fin n, 0 ≤ x i
    · refine ⟨Matrix.diagonal x, ?_, isEigenvalueVec_diagonal x⟩
      exact isKLocallyPosSemidef_of_posSemidef (n - 1) (Matrix.posSemidef_diagonal_iff.mpr hnn)
    · push Not at hnn
      obtain ⟨i₀, hi₀⟩ := hnn
      have hn2 : 2 ≤ n := by omega
      obtain ⟨t₀, ht₀_nn, hy_mem, hy_zero⟩ := exists_shift_frontier_hyperbolicConeEsymm hn2 hx
      let y : Fin n → ℝ := fun i ↦ x i - t₀
      have hy_i₀ : y i₀ < 0 := by dsimp [y]; linarith
      have hy_pos : ∀ j : Fin n, j ≠ i₀ → 0 < y j :=
        fun j hj ↦ pos_of_ne_of_neg_mem_hyperbolicConeEsymm hy_mem hy_i₀ hj
      have hy_ne : ∀ i : Fin n, y i ≠ 0 := fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hne
        · exact hy_i₀.ne
        · exact (hy_pos i hne).ne'
      have hsum_inv : ∑ i : Fin n, (y i)⁻¹ = 0 := by
        have hprod_ne : ∏ i : Fin n, y i ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ hy_ne i
        have hmul := eval_esymm_n_sub_one_eq_prod_mul_sum_inv (by omega : 1 ≤ n) hy_ne
        have h0 : (∏ i : Fin n, y i) * ∑ i : Fin n, (y i)⁻¹ = 0 := hmul.symm.trans hy_zero
        exact (mul_eq_zero.mp h0).resolve_left hprod_ne
      obtain ⟨L, hL, hL_diag, hL_eig⟩ := exists_isHermitian_diag_zero_of_sum_eq_zero hsum_inv
      obtain ⟨M', hM', hM'_unit, hM'_inv, hM'_eig⟩ :=
        exists_inv_of_isEigenvalueVec_inv hL hL_eig hy_ne
      have hM'_min : ∀ s : Finset (Fin n), s.card = n - 1 → M'.principalMinor s = 0 := by
        intro s hs
        rw [jacobi_complementary_minors hM'_unit s, hM'_inv]
        have hsc : sᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hs]
          omega
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hsc
        rw [hk, Matrix.principalMinor_eq_zero_of_row_eq_zero (Finset.mem_singleton_self k)
          (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hL_diag k), mul_zero]
      have hM'_kpsd : isKLocallyPosSemidef (n - 1) M' :=
        isKLocallyPosSemidef_n_sub_one_of_minors_zero hM' hM'_eig hy_pos hM'_min
      have ht₀_kpsd : isKLocallyPosSemidef (n - 1) (t₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
        isKLocallyPosSemidef_of_posSemidef (n - 1) (Matrix.PosSemidef.one.smul ht₀_nn)
      refine ⟨M' + t₀ • 1, hM'_kpsd.add ht₀_kpsd, ?_⟩
      have hshift : (fun i : Fin n ↦ y i + t₀) = x := by
        ext i
        simp [y]
      simpa [hshift] using hM'_eig.add_smul_one t₀

/-- **Exactness of $H(e_k^n)$ (`thm:k=n-1`)**: if $k \in \{1, n - 1, n\}$ and
$x \in H(e_k^n)$, then $x$ is the vector of eigenvalues of some matrix in $\mathcal{S}^{n,k}$. -/
theorem thm_k_n_1 {n k : ℕ} (hk : k = 1 ∨ k = n - 1 ∨ k = n) {x : Fin n → ℝ}
    (hx : x ∈ hyperbolicConeEsymm n k) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, isKLocallyPosSemidef k M ∧ IsEigenvalueVec M x := by
  rcases hk with rfl | rfl | rfl
  · exact thm_exactness_one hx
  · exact thm_exactness_n_sub_one hx
  · exact thm_exactness_self hx

/-- The set of eigenvalue vectors of matrices in $\mathcal{S}^{n, n-1}$ equals $H(e_{n-1}^n)$. -/
theorem eigenvalueVec_s_n_sub_one_eq_hyperbolicConeEsymm (n : ℕ) :
    {v : Fin n → ℝ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
      isKLocallyPosSemidef (n - 1) M ∧ IsEigenvalueVec M v} =
      hyperbolicConeEsymm n (n - 1) := by
  ext v
  refine ⟨?_, thm_exactness_n_sub_one⟩
  rintro ⟨M, hM, hv⟩
  exact hM.eigenvalueVec_mem_hyperbolicConeEsymm (Nat.sub_le n 1) hv

/-- **Convexity of eigenvalue vectors of $\mathcal{S}^{n,n-1}$**: the set of all vectors of
eigenvalues of matrices in $\mathcal{S}^{n, n-1}$ is convex. -/
theorem cor_eigenvalueVec_s_n_sub_one_convex (n : ℕ) :
    Convex ℝ {v : Fin n → ℝ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
      isKLocallyPosSemidef (n - 1) M ∧ IsEigenvalueVec M v} := by
  rw [eigenvalueVec_s_n_sub_one_eq_hyperbolicConeEsymm]
  exact convex_hyperbolicConeEsymm (Nat.sub_le n 1)

end Papers.arxiv_2012_04031
